import BinShape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace BinLog

theorem bound {v : ℝ} (hv : 0 < v) :
    v^2/(2*(1+v)) ≤ v - Real.log (1+v) := by
  let F : ℝ → ℝ := fun z => z - Real.log (1+z) - z^2/(2*(1+z))
  have der (z : ℝ) (hz : 0 ≤ z) :
      HasDerivAt F (z^2/(2*(1+z)^2)) z := by
    have hp : 0 < 1+z := by positivity
    have hz' := (hasDerivAt_id' z).const_add (1 : ℝ)
    have hx := ((hasDerivAt_id' z).sub (hz'.log hp.ne')).sub
      (((hasDerivAt_id' z).pow 2).div (hz'.const_mul (2 : ℝ))
        (show (2 : ℝ)*(1+z) ≠ 0 by positivity))
    convert hx using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  have hm : MonotoneOn F (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
      (f' := fun z => z^2/(2*(1+z)^2)) ?_ ?_ ?_
    · exact fun z hz => (der z hz).continuousAt.continuousWithinAt
    · exact fun z hz => (der z (interior_subset hz)).hasDerivWithinAt
    · intro z _
      positivity
  have h := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hv.le) hv.le
  simpa [F, sub_nonneg] using h

end BinLog
