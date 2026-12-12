import PivotDefs

namespace GLT

/-- Weight of a given active marked subset just before the t-th unit.
When there are only t-1 units, all marked voters remain. -/
def active (m t i j : ℕ) : ℚ :=
  if m < t then (if j = 0 then 1 else 0) else term m i j t

/-- Expected active weight, truncated at the quota before averaging. -/
def cap (b : List ℕ) (m t : ℕ) : ℚ :=
  subs b (fun i j w => active m t i j * (min t w : ℕ))

end GLT
