import StableAnswer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace StableModes

open Set Filter Real
open scoped Topology

/-- The change of variables on every positive interval, with reversed limits. -/
theorem interval_mass {f : ℝ → ℝ} (hf : Continuous f)
    {c l r : ℝ} (hc : 0 < c) (hl : 0 < l) (hlr : l ≤ r) :
    (∫ y in l..r, powerDensity c f y) = ∫ x in back c r..back c l, f x := by
  have hp : ∀ y ∈ uIcc l r, 0 < y := by
    rw [uIcc_of_le hlr]
    intro y hy
    exact hl.trans_le hy.1
  have hd : ∀ y ∈ uIcc l r, HasDerivAt (back c) (-(c*y)⁻¹) y := by
    intro y hy
    have hm := ((hasDerivAt_log (hp y hy).ne').neg).div_const c
    unfold back
    convert hm using 1
    rw [neg_div, div_eq_mul_inv,mul_inv_rev]
  have hu : ContinuousOn (fun y : ℝ => -(c*y)⁻¹) (uIcc l r) := by
    exact ((continuousOn_const.mul continuousOn_id).inv₀
      (fun y hy => (mul_pos hc (hp y hy)).ne')).neg
  have he := intervalIntegral.integral_comp_mul_deriv hd hu hf
  rw [intervalIntegral.integral_symm (back c l) (back c r), ← he, ← intervalIntegral.integral_neg]
  simp only [Function.comp_apply, powerDensity, div_eq_mul_inv, mul_neg, neg_neg]

/-- The shape conclusion and integral identity for the same density. -/
theorem exceptional_power {f : ℝ → ℝ} {u : ℕ → ℝ → ℝ}
    (hu : ∀ n, Built (u n)) (hl : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (ha : AnalyticOnNhd ℝ f univ) (hp : ∀ x, 0 < f x)
    {c : ℝ} (hc : 0 < c) (hcrit : c < threshold f)
    (hleft : Tendsto (tilt c f) atBot (𝓝 0))
    (hright : Tendsto (tilt c f) atTop atTop) :
    Bimodal (powerDensity c f) ∧
    ∀ l r : ℝ, 0 < l → l ≤ r →
      (∫ y in l..r, powerDensity c f y) = ∫ x in back c r..back c l, f x := by
  refine ⟨power_bimodal hu hl ha hp hc hcrit hleft hright,fun l r lp lr => ?_⟩
  exact interval_mass (continuous_iff_continuousAt.mpr fun x =>
    (ha x (mem_univ x)).continuousAt) hc lp lr


end StableModes

#print axioms StableModes.interval_mass
#print axioms StableModes.exceptional_power
