import TriplingBase
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Basic

/-! The explicit finite check of the prefix capacity inequality for horizons `2 ≤ K ≤ 8`. -/

namespace Tripling.Cap
open Finset

theorem capacity_prefix_small (K h : ℕ) (hK : 2 ≤ K) (hK8 : K ≤ 8) (hh : h < K) :
    ∑ i ∈ Icc 1 h, weight K i ≤ (7 / 3 : ℝ) * ∑ i ∈ Icc 1 h, capacity K i := by
  interval_cases K <;> interval_cases h <;>
    norm_num [Finset.sum_Icc_succ_top, weight, capacity, width, Nat.dvd_iff_mod_eq_zero]

end Tripling.Cap

#print axioms Tripling.Cap.capacity_prefix_small
