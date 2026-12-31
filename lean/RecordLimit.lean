import RecordRounding
import Mathlib.Analysis.Real.Sqrt

/-! Vanishing of the explicit perturbation bound. -/
noncomputable section
open Real Filter
open scoped Topology
namespace ForestPeak

theorem radius_limit : Tendsto radius atTop (𝓝 0) := by
  have h₀ : Tendsto (fun s : ℝ => 884/s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h₁ : Tendsto (fun s : ℝ => log s / s) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h₂ : Tendsto (fun s : ℝ => log s ^ 2 / s) atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero
  have h := (h₀.add (h₁.const_mul 190)).add (h₂.const_mul 6)
  simp only [mul_zero, add_zero] at h
  refine h.congr' (Eventually.of_forall fun s => ?_)
  unfold radius
  ring

theorem radius_root_limit : Tendsto (fun n : ℕ => radius (√(n : ℝ))) atTop (𝓝 0) := by
  exact radius_limit.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

end ForestPeak
