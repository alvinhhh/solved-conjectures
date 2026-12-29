import PowersDensity
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

set_option autoImplicit false
set_option warningAsError true

namespace PowerLaw

open MeasureTheory Real Set Filter
open scoped Topology

/-- A uniform linear bound on positive increments makes the right derivative a density. -/
theorem density_of_right {H g : ℝ → ℝ} (hm : Monotone H)
    (hb : ∃ C : ℝ, ∀ x h : ℝ, 0 < h → window H h x ≤ C*h)
    (lim : ∀ x : ℝ, Tendsto (fun h : ℝ => window H h x / h) (𝓝[>] 0) (𝓝 (g x))) :
    DensityFor H g := by
  constructor
  · intro x
    apply ge_of_tendsto (lim x)
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hp : 0 < h := hh
    exact div_nonneg (sub_nonneg.mpr (hm (le_add_of_nonneg_right hp.le))) hp.le
  obtain ⟨C, hC⟩ := hb
  have bound (x y : ℝ) (hxy : x < y) : dist (H y) (H x) ≤ C * dist y x := by
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hm hxy.le)),
      abs_of_nonneg (sub_nonneg.mpr hxy.le)]
    simpa only [window, add_comm x (y - x), sub_add_cancel] using hC x (y - x) (sub_pos.mpr hxy)
  have lip : LipschitzWith C.toNNReal H := by
    apply LipschitzWith.of_dist_le'
    intro x y
    rcases lt_trichotomy x y with h | rfl | h
    · rw [dist_comm (H x), dist_comm x]
      exact bound x y h
    · simp
    · exact bound y x h
  have heq : deriv H =ᵐ[volume] g := by
    filter_upwards [hm.ae_differentiableAt] with x hx
    apply tendsto_nhds_unique _ (lim x)
    simpa only [window, div_eq_mul_inv, smul_eq_mul, mul_comm] using
      hx.hasDerivAt.tendsto_slope_zero_right
  intro a b _
  have hac : AbsolutelyContinuousOnInterval H a b :=
    lip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hres : deriv H =ᵐ[volume.restrict (uIoc a b)] g := ae_restrict_of_ae heq
  exact ⟨hac.intervalIntegrable_deriv.congr_ae hres,
    (intervalIntegral.integral_congr_ae_restrict hres.symm).trans hac.integral_deriv_eq_sub⟩

end PowerLaw
