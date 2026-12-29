import PowersDensity
import PowersLaw
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

set_option autoImplicit false
set_option warningAsError true

namespace PowerLaw

open MeasureTheory Real Set Filter ProbabilityTheory

theorem separated_log (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hp : ∀ᵐ x ∂μ, 0 < x) (hn : ¬ ∃ c : ℝ, ∀ᵐ x ∂μ, x = c) :
    Separated (cdf (μ.map log)) := by
  let ν := μ.map log
  have hm : AEMeasurable log μ := Real.measurable_log.aemeasurable
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
  have hs : ∀ᵐ x ∂μ, log x ∈ ν.support :=
    mem_ae_of_mem_ae_map hm (show ν.support ∈ ae ν from Measure.support_mem_ae)
  obtain ⟨x, hx⟩ := hs.exists
  have pair : ∃ u v : ℝ, u ∈ ν.support ∧ v ∈ ν.support ∧ u < v := by
    by_contra h
    refine hn ⟨exp (log x), ?_⟩
    filter_upwards [hp, hs] with y hy hys
    have e : log y = log x := le_antisymm
      (le_of_not_gt fun lt => h ⟨log x, log y, hx, hys, lt⟩)
      (le_of_not_gt fun lt => h ⟨log y, log x, hys, hx, lt⟩)
    rw [← e, exp_log hy]
  have rise {u a b : ℝ} (hu : u ∈ ν.support) (ha : a < u) (hb : u < b) :
      cdf ν a < cdf ν b := by
    have mass := (Measure.mem_support_iff_forall u).mp hu (Ioc a b) (Ioc_mem_nhds ha hb)
    have eq := (cdf ν).measure_Ioc a b
    rw [measure_cdf] at eq
    rw [eq, ENNReal.ofReal_pos, sub_pos] at mass
    exact mass
  obtain ⟨u, v, hu, hv, huv⟩ := pair
  obtain ⟨b, ub, bv⟩ := exists_between huv
  obtain ⟨c, bc, cv⟩ := exists_between bv
  obtain ⟨a, au⟩ := exists_lt u
  obtain ⟨d, vd⟩ := exists_gt v
  exact ⟨a, b, c, d, au.trans ub, bc, cv.trans vd, rise hu au ub, rise hv cv vd⟩

end PowerLaw
