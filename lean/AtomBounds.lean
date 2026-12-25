import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Function
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace LatticeAtom
open Finset

/-- Unnormalized expectation. The count vector is k times the probability mass function. -/
def total (k : ℕ) (x f : ℕ → ℝ) : ℝ := ∑ t ∈ range (2*k-1), x t * f t

/-- Nonnegative counts on 0..2k-2 of total k, centered at k-1, with a common upper bound. -/
def Counts (k : ℕ) (c : ℝ) (x : ℕ → ℝ) : Prop :=
  (∀ t, 0 ≤ x t ∧ x t ≤ c) ∧ (∀ t, 2*k-1 ≤ t → x t = 0) ∧
  total k x (fun _ => 1) = k ∧ total k x (fun t => t) = (k:ℝ) * (k-1 : ℝ)

/-- The convex-order comparison with twice the discrete uniform law. -/
def Ordinary (k : ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, ConvexOn ℝ Set.univ f →
    total k x (fun t => f t) ≤ ∑ i ∈ range k, f (2*(i:ℝ))

def offset (k t : ℕ) := if k ≤ t then k-1 else 0

/-- The opposite convex-order comparison with the folded pair. -/
def Folded (k : ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, ConvexOn ℝ Set.univ f →
    2 * (∑ i ∈ range k, f i) ≤
      total k x (fun t => f (offset k t) + f ((t - offset k t : ℕ) : ℝ))

/-- Keep all even indices from 6 on. Replace the three smaller ones by 1, 2 and 3. -/
def witness (k : ℕ) (e : ℝ) (t : ℕ) : ℝ :=
  (if t = 1 then 1+e else 0) + (if t = 2 then 1-2*e else 0) +
    (if t = 3 then 1+e else 0) + (if t ∈ (Ico 3 k).image (2*·) then 1 else 0)

variable {k : ℕ} {c e : ℝ}

theorem total_witness (hk : 3 ≤ k) (e : ℝ) (f : ℕ → ℝ) :
    total k (witness k e) f = (1+e)*f 1 + (1-2*e)*f 2 + (1+e)*f 3 +
      ∑ i ∈ Ico 3 k, f (2*i) := by
  have h1 : 1 ∈ range (2*k-1) := mem_range.mpr (by omega)
  have h2 : 2 ∈ range (2*k-1) := mem_range.mpr (by omega)
  have h3 : 3 ∈ range (2*k-1) := mem_range.mpr (by omega)
  have htail : (range (2*k-1)).filter (fun t => t ∈ (Ico 3 k).image (2*·)) =
      (Ico 3 k).image (2*·) := by
    ext t
    rw [mem_filter, and_iff_right_iff_imp]
    intro ht
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
    have := mem_Ico.mp hi
    exact mem_range.mpr (by omega)
  simp only [total, witness, add_mul, ite_mul, zero_mul, one_mul, sum_add_distrib,
    sum_ite_eq', ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
  rw [← sum_filter, htail, sum_image]
  intro i _ j _ h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h

theorem counts (hk : 3 ≤ k) (he : 0 ≤ e) (he' : e ≤ 1/2) (hc : 1+e ≤ c) :
    Counts k c (witness k e) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    by_cases h : t ∈ (Ico 3 k).image (2*·)
    · obtain ⟨i,hi,h'⟩ := mem_image.mp h
      have := mem_Ico.mp hi
      rw [witness, ite_eq_left h, ite_eq_right (by omega : t ≠ 1), ite_eq_right (by omega : t ≠ 2),
        ite_eq_right (by omega : t ≠ 3)]
      constructor <;> linarith
    · rw [witness, ite_eq_right h]
      split_ifs <;> constructor <;> first | omega | linarith
  · intro t ht
    have hn : t ∉ (Ico 3 k).image (2*·) := by
      intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have := mem_Ico.mp hi
      omega
    simp [witness, hn, show t ≠ 1 by omega, show t ≠ 2 by omega, show t ≠ 3 by omega]
  · rw [total_witness hk]
    have h := sum_range_add_sum_Ico (fun _ => (1:ℝ)) hk
    rw [sum_const, card_range, nsmul_eq_mul, sum_const (s := range k), card_range,
      nsmul_eq_mul] at h
    norm_num at h ⊢
    linarith
  · rw [total_witness hk]
    have h := sum_range_add_sum_Ico (fun i => ((2*i:ℕ):ℝ)) hk
    have hsum : (∑ i ∈ range k, ((2*i:ℕ):ℝ)) = (k:ℝ) * (k-1 : ℝ) := by
      have hn := congrArg (Nat.cast : ℕ → ℝ) (sum_range_id_mul_two k)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sum] at hn
      simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hn ⊢
      rw [← Finset.mul_sum, mul_comm]
      exact hn
    rw [hsum] at h
    norm_num [sum_range_succ] at h
    push_cast
    linarith

private lemma mid {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (x y z : ℝ)
    (h : x+y = 2*z) : 2*f z ≤ f x + f y := by
  have hh := hf.2 (Set.mem_univ x) (Set.mem_univ y)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hh
  rw [show 1/2*x + 1/2*y = z by linarith] at hh
  linarith

theorem ordinary (hk : 3 ≤ k) (he : 0 ≤ e) (he' : e ≤ 1/2) :
    Ordinary k (witness k e) := by
  intro f hf
  rw [total_witness hk, ← sum_range_add_sum_Ico (fun i => f (2*(i:ℝ))) hk]
  norm_num [sum_range_succ]
  have h1 := mid hf 0 2 1 (by norm_num)
  have h2 := mid hf 2 4 3 (by norm_num)
  have h3 := mid hf 0 4 2 (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1+e),
    mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1+e),
    mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 1-e)]

theorem folded (hk : 4 ≤ k) (he : 0 ≤ e) : Folded k (witness k e) := by
  intro f hf
  have hk3 : 3 ≤ k := by omega
  rw [total_witness hk3, ← sum_range_add_sum_Ico (fun i => f i) hk3, mul_add]
  refine add_le_add ?_ ?_
  · have h1 := mid hf 0 2 1 (by norm_num)
    have h2 := mid hf 1 3 2 (by norm_num)
    norm_num [sum_range_succ, offset, show ¬ k ≤ 1 by omega,
      show ¬ k ≤ 2 by omega, show ¬ k ≤ 3 by omega]
    linarith only [h1, mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1+e)]
  · rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    apply mid hf
    have hh : offset k (2*i) ≤ 2*i := by unfold offset; split <;> omega
    rw [Nat.cast_sub hh, Nat.cast_mul, Nat.cast_ofNat]
    ring

end LatticeAtom

#print axioms LatticeAtom.total
#print axioms LatticeAtom.Counts
#print axioms LatticeAtom.Ordinary
#print axioms LatticeAtom.offset
#print axioms LatticeAtom.Folded
#print axioms LatticeAtom.witness
#print axioms LatticeAtom.total_witness
#print axioms LatticeAtom.counts
#print axioms LatticeAtom.ordinary
#print axioms LatticeAtom.folded
