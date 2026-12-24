import TriplingBase
import TriplingCapSmall
import TriplingCapLarge

/-! Prefix capacity inequality for the tripling rule, all horizons `K ≥ 2`. -/

namespace Tripling
open Finset

theorem capacity_prefix (K h : ℕ) (hK : 2 ≤ K) (hh : h < K) :
    ∑ i ∈ Icc 1 h, weight K i ≤ (7/3 : ℝ) * ∑ i ∈ Icc 1 h, capacity K i := by
  rcases Nat.lt_or_ge K 9 with h9 | h9
  · exact Cap.capacity_prefix_small K h hK (by omega) hh
  · exact Cap.capacity_prefix_large K h h9 hh

end Tripling

#print axioms Tripling.capacity_prefix
