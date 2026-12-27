import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Rounding a feasible margin point

The hypotheses on the sum of the errors are scalar tests on the scale.
The conclusion applies to every coalition simultaneously.
-/

namespace IntegerRounding

open Finset

variable {I : Type*} [Fintype I]

def Separates (q : ℝ) (w : I → ℝ) (Q : ℤ) (W : I → ℤ) : Prop :=
  1 ≤ Q ∧ (∀ i, 1 ≤ W i) ∧
  ∀ S : Finset I, (q ≤ ∑ i ∈ S, w i → Q ≤ ∑ i ∈ S, W i) ∧
    ((∑ i ∈ S, w i) ≤ q-1 → (∑ i ∈ S, W i) ≤ Q-1)

noncomputable def increase (w : I → ℝ) (t : ℝ) (V : I → ℤ) : ℝ :=
  ∑ i, max ((V i : ℝ) - t*w i) 0

private theorem part_bounds (S : Finset I) (e : I → ℝ) :
    (∑ i, max (e i) 0) - (∑ i, |e i|) ≤ ∑ i ∈ S, e i ∧
    (∑ i ∈ S, e i) ≤ ∑ i, max (e i) 0 := by
  have part_le (f : I → ℝ) : (∑ i ∈ S, f i) ≤ ∑ i, max (f i) 0 := by
    exact (sum_le_sum (s := S) (fun i _ => le_max_left (f i) 0)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => le_max_right (f i) 0))
  refine ⟨?_, part_le e⟩
  have h := part_le (fun i => -e i)
  have id : (∑ i, |e i|) = (∑ i, max (e i) 0) + ∑ i, max (-e i) 0 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases le_total 0 (e i) with hi|hi
    · rw [abs_of_nonneg hi, max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), add_zero]
    · rw [abs_of_nonpos hi, max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), zero_add]
  rw [sum_neg_distrib] at h
  linarith

theorem round_by_error (q t : ℝ) (w : I → ℝ) (V : I → ℤ)
    (hq : 1 ≤ q) (hw : ∀ i, 1 ≤ w i)
    (good : (∑ i, |(V i : ℝ) - t*w i|) < t) :
    Separates q w (⌊t*(q-1) + increase w t V⌋+1) V := by
  have ht : 0 < t := lt_of_le_of_lt (sum_nonneg fun i _ => abs_nonneg _) good
  have hpos : 0 ≤ increase w t V := sum_nonneg fun i _ => le_max_right _ _
  have hquota := Int.floor_nonneg.mpr (add_nonneg
    (mul_nonneg ht.le (sub_nonneg.mpr hq)) hpos)
  refine ⟨by omega, ?_, ?_⟩
  · intro i
    have he := single_le_sum (s := univ)
      (f := fun j => |(V j : ℝ) - t*w j|) (fun _ _ => abs_nonneg _) (mem_univ i)
    have hi := (abs_lt.mp (he.trans_lt good)).1
    have hp : (0 : ℝ) < V i := by linarith [mul_le_mul_of_nonneg_left (hw i) ht.le]
    have : (0 : ℤ) < V i := by exact_mod_cast hp
    omega
  · intro S
    have hb := part_bounds S (fun i => (V i : ℝ) - t*w i)
    rw [sum_sub_distrib, ← mul_sum] at hb
    have he : (∑ i ∈ S, (V i : ℝ)) = ((∑ i ∈ S, V i : ℤ) : ℝ) := by push_cast; rfl
    rw [he] at hb
    unfold increase
    constructor
    · intro win
      have hh : ⌊t*(q-1) + ∑ i, max ((V i : ℝ) - t*w i) 0⌋ < ∑ i ∈ S, V i := by
        apply Int.floor_lt.mpr
        linarith [mul_le_mul_of_nonneg_left win ht.le, hb.1]
      omega
    · intro lose
      rw [add_sub_cancel_right]
      apply Int.le_floor.mpr
      linarith [mul_le_mul_of_nonneg_left lose ht.le, hb.2]

theorem floor_rule (q t : ℝ) (w : I → ℝ)
    (hq : 1 ≤ q) (hw : ∀ i, 1 ≤ w i)
    (good : (∑ i, (t*w i - ⌊t*w i⌋)) < t) :
    Separates q w (⌊t*(q-1)⌋+1) (fun i => ⌊t*w i⌋) := by
  have err : (∑ i, |(⌊t*w i⌋ : ℝ) - t*w i|) < t := by
    simp only [abs_of_nonpos (sub_nonpos.mpr (Int.floor_le _)), neg_sub]
    exact good
  have zero : increase w t (fun i => ⌊t*w i⌋) = 0 := by
    apply sum_eq_zero
    intro i _
    exact max_eq_right (sub_nonpos.mpr (Int.floor_le _))
  have h := round_by_error q t w (fun i => ⌊t*w i⌋) hq hw err
  rwa [zero, add_zero] at h

theorem nearest_rule (q t : ℝ) (w : I → ℝ) (V : I → ℤ)
    (hq : 2 ≤ q) (hw : ∀ i, 1 ≤ w i)
    (near : ∀ i, V i = ⌊t*w i + 1/2⌋)
    (good : (∑ i, |(V i : ℝ) - t*w i|) < t) :
    Separates q w (⌊t*(q-1) + increase w t V⌋+1) V ∧
    (((⌊t*(q-1) + increase w t V⌋+1 : ℤ) : ℝ) ≤ (t+1/2)*q) ∧
    ∀ i, (V i : ℝ) ≤ (t+1/2)*w i := by
  refine ⟨round_by_error q t w V (by linarith) hw good, ?_, ?_⟩
  · have H : increase w t V < t := by
      apply lt_of_le_of_lt _ good
      apply sum_le_sum
      exact fun i _ => max_le (le_abs_self _) (abs_nonneg _)
    push_cast
    linarith [Int.floor_le (t*(q-1) + increase w t V)]
  · intro i
    rw [near i]
    linarith [Int.floor_le (t*w i + 1/2), hw i]

end IntegerRounding

#print axioms IntegerRounding.round_by_error
#print axioms IntegerRounding.floor_rule
#print axioms IntegerRounding.nearest_rule
