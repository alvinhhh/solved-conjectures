import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Push
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Inversion of the two-point product observation grid. -/
noncomputable section
namespace ChannelGrid
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

def bitMass (t : ℝ) (b : Bool) : ℝ := if b then t else 1-t

def average (t : I → Bool → ℝ) (f : (I → Bool) → ℝ) (y : I → Bool) : ℝ :=
  ∑ x : I → Bool, (∏ i, bitMass (t i (y i)) (x i)) * f x

def coeff (s : Bool → ℝ) (x y : Bool) : ℝ :=
  let a : ℝ := if x then 1 else 0
  (if y then (a - s false) else (s true - a)) / (s true - s false)

theorem coeff_sum {s : Bool → ℝ} (hs : s true ≠ s false) (x : Bool) :
    ∑ y, coeff s x y = 1 := by
  have hd := sub_ne_zero.mpr hs
  rw [Fintype.sum_bool]
  simp only [coeff, ite_true, Bool.false_eq_true, ite_false]
  field_simp
  ring

theorem cancel_bit {s : Bool → ℝ} (hs : s true ≠ s false) (x z : Bool) :
    ∑ y, coeff s x y * bitMass (s y) z = if x = z then 1 else 0 := by
  have hd := sub_ne_zero.mpr hs
  rw [Fintype.sum_bool]
  cases x <;> cases z <;> simp [coeff,bitMass] <;> field_simp <;> ring

theorem recover {t : I → Bool → ℝ} (ht : ∀ i, t i true ≠ t i false)
    (f : (I → Bool) → ℝ) (x : I → Bool) :
    ∑ y : I → Bool, (∏ i, coeff (t i) (x i) (y i)) * average t f y = f x := by
  simp only [average, mul_sum, ← mul_assoc, ← prod_mul_distrib]
  rw [sum_comm]
  simp_rw [← sum_mul]
  have cancel (z : I → Bool) :
      (∑ y : I → Bool, ∏ i, coeff (t i) (x i) (y i) * bitMass (t i (y i)) (z i)) =
      if z = x then 1 else 0 := by
    rw [← Fintype.prod_sum (κ := fun _ : I => Bool)
      (fun i b => coeff (t i) (x i) b * bitMass (t i b) (z i))]
    simp_rw [cancel_bit (ht _)]
    split
    · rename_i e
      simp [e]
    · rename_i e
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ z i := by
        by_contra! h
        exact e (funext h).symm
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  simp_rw [cancel]
  simp

theorem depends {t : I → Bool → ℝ} (ht : ∀ i, t i true ≠ t i false)
    (f : (I → Bool) → ℝ) (i : I) (r : Bool → ℝ)
    (h : ∀ y, average t f y = r (y i)) (x : I → Bool) :
    f x = ∑ b, coeff (t i) (x i) b * r b := by
  let w (j : I) (b : Bool) := coeff (t j) (x j) b * (if j = i then r b else 1)
  have one (j : I) (hj : j ≠ i) : ∑ b, w j b = 1 := by
    simpa [w,hj] using coeff_sum (ht j) (x j)
  calc
    _ = ∑ y : I → Bool, ∏ j, w j (y j) := by
      rw [← recover ht f x]
      refine sum_congr rfl fun y _ => ?_
      simp only [h,w,prod_mul_distrib]
      simp
    _ = ∏ j, ∑ b, w j b := (Fintype.prod_sum (κ := fun _ : I => Bool) w).symm
    _ = _ := by
      rw [prod_eq_single i (fun j _ hj => one j hj) (fun hi => (hi (mem_univ i)).elim)]
      simp [w]

end ChannelGrid

#print axioms ChannelGrid.bitMass
#print axioms ChannelGrid.average
#print axioms ChannelGrid.coeff
#print axioms ChannelGrid.coeff_sum
#print axioms ChannelGrid.cancel_bit
#print axioms ChannelGrid.recover
#print axioms ChannelGrid.depends
