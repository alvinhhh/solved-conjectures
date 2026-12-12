import WindowTest
import GapBounds
import GapSharp

namespace PackingCutoff

/-- The least universal power test at positive overlap, with all valid
test lengths characterized by the same threshold. -/
theorem test_iff (m J : ℕ) (hm : 0 < m) (hJ : 2 ≤ J) :
    Test m J ↔ cutoff m ≤ J :=
  test_iff_of_bounds_sharp bounds sharp m J hm hJ

end PackingCutoff

#print axioms PackingCutoff.test_iff
