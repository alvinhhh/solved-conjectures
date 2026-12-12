import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Field.ZMod
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fourier loss bound over the ternary field

The Fourier estimate in the hyperplane reduction of `lead/ternary/corrected.md`.
We pair conjugate characters by using the real kernel 3·1_{0} − 1.
-/

open Finset

namespace Ternary
noncomputable section

private def K (a : ZMod 3) : ℝ := if a = 0 then 2 else -1

private lemma K_neg (a : ZMod 3) : K (-a) = K a := by simp [K]

private lemma K_product (a c : ZMod 3) :
    K (a + c) + K (a - c) = K a * K c := by
  by_cases ha : a = 0
  · rw [ha, zero_add, zero_sub, K_neg, show K 0 = 2 by simp [K], two_mul]
  by_cases hc : c = 0
  · rw [hc, add_zero, sub_zero, show K 0 = 2 by simp [K], mul_two]
  have h : ∀ i j : ZMod 3, i ≠ 0 → j ≠ 0 →
      (i + j = 0 ∧ i - j ≠ 0) ∨ (i + j ≠ 0 ∧ i - j = 0) := by decide
  rcases h a c ha hc with ⟨hp, hm⟩ | ⟨hp, hm⟩ <;> norm_num [K, ha, hc, hp, hm]

private lemma K_sub (a i : ZMod 3) :
    K (a - i) = (if a = i then 3 else 0) - 1 := by
  by_cases h : a = i <;> norm_num [K, sub_eq_zero, h]

private lemma K_inner (a b : ZMod 3) :
    (∑ i : ZMod 3, K (a - i) * K (b - i)) = 3 * K (a - b) := by
  have hz : (∑ i : ZMod 3, K (a - i)) = 0 := by
    simp_rw [K_sub, sum_sub_distrib]
    simp [sum_ite_eq, ZMod.card]
  simp_rw [K_sub b, mul_sub, mul_one, mul_ite, mul_zero, sum_sub_distrib]
  rw [hz, sub_zero, sum_ite_eq, ite_eq_left (mem_univ _), mul_comm]

private lemma sum_outer {α β : Type*} (s : Finset α) (t : Finset β)
    (g : α → β → β → ℝ) :
    ∑ i ∈ s, ∑ x ∈ t, ∑ y ∈ t, g i x y =
      ∑ x ∈ t, ∑ y ∈ t, ∑ i ∈ s, g i x y := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

variable {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]

/-- At zero shift this is three times the number of ordered pairs in the
same fiber, minus the square of the size of B. -/
private def corr (B : Finset V) (f : V →ₗ[ZMod 3] ZMod 3) (v : V) : ℝ :=
  ∑ x ∈ B, ∑ y ∈ B, K (f (x + v - y))

private lemma weight_nonneg (B : Finset V) (f : V →ₗ[ZMod 3] ZMod 3) : 0 ≤ corr B f 0 := by
  have h : (∑ i : ZMod 3, (∑ x ∈ B, K (f x - i)) ^ 2) = 3 * corr B f 0 := by
    simp only [sq, sum_mul, mul_sum, corr, add_zero, map_sub]
    rw [sum_outer]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => K_inner _ _
  have h' := sum_nonneg (s := (univ : Finset (ZMod 3)))
    (fun i _ => sq_nonneg (∑ x ∈ B, K (f x - i)))
  linarith only [h, h']

private lemma corr_shift (B : Finset V) (f : V →ₗ[ZMod 3] ZMod 3) (v : V) :
    2 * corr B f v = corr B f 0 * K (f v) := by
  rw [two_mul]
  unfold corr
  conv_lhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib, sum_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [add_zero, show x + v - y = (x - y) + v by abel,
      show y + v - x = -((x - y) - v) by abel, map_neg, K_neg, map_add, map_sub f (x-y) v,
      K_product]

private lemma separating {w : V} (hw : w ≠ 0) : ∃ g : V →ₗ[ZMod 3] ZMod 3, g w ≠ 0 := by
  let e := Module.Basis.ofVectorSpace (ZMod 3) V
  by_contra! h
  apply hw
  apply e.repr.injective
  rw [map_zero]
  exact Finsupp.ext fun i => h (e.coord i)

private lemma drop_count (A B : Finset V) (f : V →ₗ[ZMod 3] ZMod 3) :
    (∑ v ∈ A, (corr B f 0 - corr B f v)) =
      (3 / 2 : ℝ) * corr B f 0 * (A.filter fun v => f v ≠ 0).card := by
  rw [← sum_boole (fun v => f v ≠ 0) A, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have hv := corr_shift B f v
  by_cases h : f v = 0 <;> simp [K, h] at hv ⊢ <;> linarith only [hv]

private lemma weight_zero (B : Finset V) :
    corr B (0 : V →ₗ[ZMod 3] ZMod 3) 0 = 2 * (B.card : ℝ) ^ 2 := by
  simp [corr, K]
  ring

variable [Fintype V] [DecidableEq V]

private def dualEquiv : V ≃ (V →ₗ[ZMod 3] ZMod 3) :=
  (Module.Basis.ofVectorSpace (ZMod 3) V).toDualEquiv.toEquiv

section DualSums

local instance dualFin : Fintype (V →ₗ[ZMod 3] ZMod 3) :=
  Fintype.ofEquiv V dualEquiv

private lemma orthogonal (w : V) :
    (∑ f : V →ₗ[ZMod 3] ZMod 3, K (f w)) = if w = 0 then 2 * (Fintype.card V : ℝ) else 0 := by
  by_cases hw : w = 0
  · rw [ite_eq_left hw, hw]
    simp [K, ← Fintype.card_congr (dualEquiv (V := V)), mul_comm]
  rw [ite_eq_right hw]
  obtain ⟨g, hg⟩ := separating hw
  have hp := Equiv.sum_comp (Equiv.addRight g) (fun f : V →ₗ[ZMod 3] ZMod 3 => K (f w))
  have hm := Equiv.sum_comp (Equiv.addRight (-g)) (fun f : V →ₗ[ZMod 3] ZMod 3 => K (f w))
  have h := congrArg₂ (· + ·) hp hm
  change (∑ f : V →ₗ[ZMod 3] ZMod 3, K (f w + g w)) + (∑ f : V →ₗ[ZMod 3] ZMod 3, K (f w + -g w)) =
    (∑ f : V →ₗ[ZMod 3] ZMod 3, K (f w)) + (∑ f : V →ₗ[ZMod 3] ZMod 3, K (f w)) at h
  rw [← sum_add_distrib] at h
  simp only [← sub_eq_add_neg, K_product, ← sum_mul, show K (g w) = -1 by simp [K, hg]] at h
  linarith only [h]

private lemma sum_corr (B : Finset V) (v : V) :
    (∑ f : V →ₗ[ZMod 3] ZMod 3, corr B f v) =
      ∑ x ∈ B, if x + v ∈ B then 2 * (Fintype.card V : ℝ) else 0 := by
  unfold corr
  rw [sum_outer]
  simp_rw [orthogonal, sub_eq_zero, sum_ite_eq]

private lemma sum_weight (B : Finset V) :
    (∑ f : V →ₗ[ZMod 3] ZMod 3, corr B f 0) = 2 * (Fintype.card V : ℝ) * B.card := by
  rw [sum_corr]
  calc
    _ = ∑ _x ∈ B, 2 * (Fintype.card V : ℝ) :=
      sum_congr rfl fun x hx => by simp [hx]
    _ = _ := by simp [mul_comm]

/-- The dual sum of the correlation drop is twice the space size times
the number of elements leaving B. -/
private lemma sum_drop (B : Finset V) (v : V) :
    (∑ f : V →ₗ[ZMod 3] ZMod 3, (corr B f 0 - corr B f v)) =
      2 * (Fintype.card V : ℝ) * (B.filter fun x => x + v ∉ B).card := by
  rw [sum_sub_distrib, sum_corr, sum_corr, ← sum_sub_distrib,
    ← sum_boole (fun x => x + v ∉ B) B, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  by_cases h : x + v ∈ B <;> simp [hx, h]

private lemma fourier_sum (A B : Finset V) (b : ℝ)
    (hb : ∀ f : V →ₗ[ZMod 3] ZMod 3, f ≠ 0 → b ≤ ((A.filter fun v => f v ≠ 0).card : ℝ)) :
    (3 / 2 : ℝ) * b * (2 * (Fintype.card V : ℝ) * B.card - 2 * (B.card : ℝ) ^ 2) ≤
      2 * (Fintype.card V : ℝ) *
        ∑ v ∈ A, ((B.filter fun x => x + v ∉ B).card : ℝ) := by
  classical
  let S : Finset (V →ₗ[ZMod 3] ZMod 3) := univ.erase 0
  have hw : ∑ f ∈ S, corr B f 0 =
      2 * (Fintype.card V : ℝ) * B.card - 2 * (B.card : ℝ) ^ 2 := by
    rw [eq_sub_iff_add_eq, ← weight_zero, ← sum_weight]
    exact sum_erase_add _ _ (mem_univ _)
  have hd : ∑ f ∈ S, ∑ v ∈ A, (corr B f 0 - corr B f v) =
      2 * (Fintype.card V : ℝ) *
        ∑ v ∈ A, ((B.filter fun x => x + v ∉ B).card : ℝ) := by
    have hz : (∑ v ∈ A, (corr B (0 : V →ₗ[ZMod 3] ZMod 3) 0 - corr B 0 v)) = 0 := by
      simp [corr]
    calc
      _ = ∑ f : V →ₗ[ZMod 3] ZMod 3, ∑ v ∈ A, (corr B f 0 - corr B f v) := by
        have ha := sum_erase_add univ (fun f : V →ₗ[ZMod 3] ZMod 3 => ∑ v ∈ A,
          (corr B f 0 - corr B f v)) (mem_univ 0)
        rw [hz, add_zero] at ha
        exact ha
      _ = _ := by rw [sum_comm, mul_sum]; exact sum_congr rfl fun v _ => sum_drop B v
  rw [← hw, ← hd, mul_sum]
  refine sum_le_sum fun f hf => ?_
  rw [drop_count, mul_right_comm]
  exact mul_le_mul_of_nonneg_left (hb f (mem_erase.mp hf).1)
    (mul_nonneg (by norm_num) (weight_nonneg B f))

end DualSums

/-- Fourier loss bound. Each nonzero linear form is nonzero on at least
`b` members of A. The sum counts ordered pairs (v,x) in A × B with x+v outside B. -/
theorem fourier_lower_bound (A B : Finset V) (b : ℝ)
    (hb : ∀ f : V →ₗ[ZMod 3] ZMod 3, f ≠ 0 →
      b ≤ ((A.filter fun v => f v ≠ 0).card : ℝ)) :
    (∑ v ∈ A, ((B.filter fun x => x + v ∉ B).card : ℝ)) ≥
      (3 / 2 : ℝ) * b * (B.card : ℝ) * (1 - (B.card : ℝ) / (Fintype.card V : ℝ)) := by
  have hN : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ (mul_pos (show (0 : ℝ) < 2 by norm_num) hN)
  refine le_trans (le_of_eq ?_) (fourier_sum A B b hb)
  field_simp

end
end Ternary

#print axioms Ternary.fourier_lower_bound
