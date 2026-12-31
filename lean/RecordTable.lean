import RecordInteger

/-! Exact reformulation of the forest part of Proposition 2.9, including
the lower summation index and all entries outside the triangle. -/
noncomputable section
open Real Finset
namespace ForestPeak

def IsRecordTable (r : ℕ → ℕ → ℕ) : Prop :=
  r 0 0 = 1 ∧ (∀ n, r (n+1) 0 = 0) ∧ (∀ n k, n < k → r n k = 0) ∧
  ∀ n k, k ≤ n → r (n+1) (k+1) =
    ∑ i ∈ Ico k (n+1), n.choose i * (i+1) * (n-i+1)^(n-i-1) * r i k

theorem count_delete (n k : ℕ) :
    count (n+1) (k+1) =
      ∑ i ∈ range (n+1), n.choose i * (i+1) * (n-i+1)^(n-i-1) * count i k := by
  unfold count
  rw [byRecords]

theorem count_outside {n k : ℕ} (hn : n < k) : count n k = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    cases n with
    | zero => rw [count, byRecords]
    | succ n =>
      rw [count_delete]
      refine sum_eq_zero fun i hi => ?_
      have := mem_range.mp hi
      rw [ih (by omega : i < k), mul_zero]

theorem count_table : IsRecordTable count := by
  refine ⟨?_, ?_, fun _ _ h => count_outside h, ?_⟩
  · rw [count, byRecords, ite_eq_left rfl]
  · intro n
    rw [count, byRecords, ite_eq_right (Nat.succ_ne_zero n)]
  intro n k _
  rw [count_delete]
  symm
  refine sum_subset (fun i h => mem_range.mpr (mem_Ico.mp h).2) ?_
  intro i hi hout
  have hlt : i < k := lt_of_not_ge fun h => hout (mem_Ico.mpr ⟨h, mem_range.mp hi⟩)
  rw [count_outside hlt, mul_zero]

theorem table_iff (r : ℕ → ℕ → ℕ) : IsRecordTable r ↔ r = count := by
  refine ⟨fun h => ?_, fun h => h.symm ▸ count_table⟩
  funext n k
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => exact h.1.trans count_table.1.symm
    | succ n => exact (h.2.1 n).trans (count_table.2.1 n).symm
  | succ k ih =>
    by_cases hn : n < k+1
    · exact (h.2.2.1 _ _ hn).trans (count_outside hn).symm
    cases n with
    | zero => omega
    | succ n =>
      have hkn : k ≤ n := by omega
      rw [h.2.2.2 n k hkn, count_table.2.2.2 n k hkn]
      exact sum_congr rfl fun i _ => by rw [ih i]

theorem count_positive {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : 0 < count n k := by
  have h := row_pos hk hkn
  rw [← count_row hk hkn] at h
  exact_mod_cast h

theorem mode_exists_count {n : ℕ} (hn : 1 ≤ n) : ∃ j, CountMode n j := by
  obtain ⟨j, hj⟩ := exists_mode hn
  exact ⟨j, count_mode_iff.mpr hj⟩

theorem count_away {n j : ℕ} (h : CountMode n j)
    (hd : ∀ z : ℤ, radius (√(n : ℝ)) ≤ |prediction (√(n : ℝ)) - z|) :
    ⌊prediction (√(n : ℝ))⌋ = (j : ℤ) :=
  away_floor (count_mode_iff.mp h) hd

theorem count_unique_away {n : ℕ} (hn : 1 ≤ n)
    (hd : ∀ z : ℤ, radius (√(n : ℝ)) ≤ |prediction (√(n : ℝ)) - z|) :
    ∃! j, CountMode n j := by
  obtain ⟨j, hj, hu⟩ := unique_away hn hd
  exact ⟨j, count_mode_iff.mpr hj, fun i hi => hu i (count_mode_iff.mp hi)⟩

open Filter
open scoped Topology

theorem count_eventual_rounding {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, CountMode n j →
      ∃ η : ℝ, |η| < ε ∧
        ⌊√(n : ℝ) + log (√(n : ℝ)) + eulerMascheroniConstant + η⌋ = (j : ℤ) := by
  filter_upwards [eventual_rounding hε] with n hn
  exact fun j hj => hn j (count_mode_iff.mp hj)

end ForestPeak
