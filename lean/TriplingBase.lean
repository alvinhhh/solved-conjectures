import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

namespace Tripling
open Finset

/-- Width of the portion of the scoring interval before the horizon K (excluded). -/
def width (K i : ℕ) : ℝ := (min (2*i) (K-i) : ℕ)

noncomputable def capacity (K i : ℕ) : ℝ := width K i ^ 2 / (2 * (i : ℝ))

/-- Coefficients after collecting one remaining suffix at small horizons. -/
noncomputable def weight (K i : ℕ) : ℝ :=
  if K ≤ 8 then (if 3 ∣ i then 2 else 1) * width K i else 3/2 * width K i

end Tripling

#print axioms Tripling.width
#print axioms Tripling.capacity
#print axioms Tripling.weight
