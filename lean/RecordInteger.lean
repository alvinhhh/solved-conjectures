import RecordDeletion
import RecordPeaks

/-! Theorems for the natural number table from the deletion recurrence. -/
noncomputable section
open Finset Real
namespace ForestPeak

def byRecords : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 1 else 0
  | _+1, 0 => 0
  | k+1, n+1 => ∑ i ∈ range (n+1), n.choose i * (i+1) * (n-i+1)^(n-i-1) * byRecords k i
termination_by k _ => k

def count (n k : ℕ) : ℕ := byRecords k n

theorem count_labeled (n k : ℕ) : (count n k : ℝ) = labeled n k := by
  unfold count
  induction k generalizing n with
  | zero =>
    rw [byRecords, labeled_base]
    split <;> simp
  | succ k ih =>
    cases n with
    | zero => rw [byRecords, labeled_empty, Nat.cast_zero]
    | succ n =>
      rw [byRecords, labeled_delete, Nat.cast_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, ih]

theorem count_row {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (count n k : ℝ) = forestRow n k := (count_labeled n k).trans (labeled_row hk hkn)

theorem count_strict {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    count n (k-1)*count n (k+1) < (count n k)^2 := by
  have h := strict_log_concavity hk hkn
  rw [← count_row (by omega : 1 ≤ k-1) (by omega : k-1 ≤ n),
    ← count_row (by omega : 1 ≤ k+1) hkn, ← count_row (by omega : 1 ≤ k) hkn.le] at h
  exact_mod_cast h

def CountMode (n j : ℕ) : Prop :=
  1 ≤ j ∧ j ≤ n ∧ ∀ i, 1 ≤ i → i ≤ n → count n i ≤ count n j

theorem count_mode_iff {n j : ℕ} : CountMode n j ↔ IsMode n j := by
  constructor
  · rintro ⟨hj, hjn, hm⟩
    refine ⟨hj, hjn, fun i hi hin => ?_⟩
    rw [← count_row hi hin, ← count_row hj hjn]
    exact_mod_cast hm i hi hin
  rintro ⟨hj, hjn, hm⟩
  refine ⟨hj, hjn, fun i hi hin => ?_⟩
  have e := hm i hi hin
  rw [← count_row hi hin, ← count_row hj hjn] at e
  exact_mod_cast e

theorem count_mode_span {n i j : ℕ} (hi : CountMode n i) (hj : CountMode n j) :
    j ≤ i+1 := mode_span (count_mode_iff.mp hi) (count_mode_iff.mp hj)

theorem count_mode_interval {n j : ℕ} (h : CountMode n j) :
    leftThreshold (j-1) ≤ (n : ℝ) ∧ (n : ℝ) ≤ rightThreshold n j :=
  mode_interval (count_mode_iff.mp h)

theorem count_mode_rounding {n j : ℕ} (h : CountMode n j) :
    ∃ η : ℝ, |η| < radius (√(n : ℝ)) ∧
      ⌊√(n : ℝ) + log (√(n : ℝ)) + eulerMascheroniConstant + η⌋ = (j : ℤ) :=
  mode_rounding (count_mode_iff.mp h)

end ForestPeak
