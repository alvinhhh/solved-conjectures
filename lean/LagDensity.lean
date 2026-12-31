import Mathlib.Probability.Distributions.Gamma
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace LagCounter

noncomputable def segmentLaw : Measure ℝ :=
  volume.restrict (Icc (1/2 : ℝ) (3/2 : ℝ))

theorem segment_probability : IsProbabilityMeasure segmentLaw where
  measure_univ := by
    rw [segmentLaw, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num

theorem density_ratio {s : ℝ} (hs : 0 < s) :
    segmentLaw ≪ gammaMeasure s 1 ∧
    llr segmentLaw (gammaMeasure s 1) =ᵐ[segmentLaw]
      fun x => Real.log (1 / gammaPDFReal s 1 x) := by
  let I := Icc (1/2 : ℝ) (3/2 : ℝ)
  let f := gammaPDF s 1
  let g : ℝ → ℝ≥0∞ := I.indicator (fun x => (f x)⁻¹)
  have hf : Measurable f := (measurable_gammaPDFReal s 1).ennreal_ofReal
  have hg : Measurable g := hf.inv.indicator measurableSet_Icc
  have hmul : f * g = I.indicator 1 := by
    funext x
    rw [Pi.mul_apply]
    by_cases hx : x ∈ I
    · have hx0 : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hx.1
      have hp := gammaPDFReal_pos hs zero_lt_one hx0
      simp only [g, indicator_of_mem hx, Pi.one_apply]
      exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    · simp [g, hx]
  have hid : (gammaMeasure s 1).withDensity g = segmentLaw := by
    change (volume.withDensity f).withDensity g = volume.restrict I
    rw [← withDensity_mul volume hf hg, hmul, withDensity_indicator_one measurableSet_Icc]
  have hac : segmentLaw ≪ gammaMeasure s 1 :=
    hid ▸ withDensity_absolutelyContinuous (gammaMeasure s 1) g
  have := isProbabilityMeasure_gammaMeasure hs zero_lt_one
  have hrn := Measure.rnDeriv_withDensity (gammaMeasure s 1) hg
  rw [hid] at hrn
  refine ⟨hac, ?_⟩
  have hin : ∀ᵐ x ∂segmentLaw, x ∈ I := ae_restrict_mem measurableSet_Icc
  filter_upwards [hac.ae_eq hrn, hin] with x hx hxi
  simp only [llr, hx, g, indicator_of_mem hxi, ENNReal.toReal_inv, f, gammaPDF,
    ENNReal.toReal_ofReal (gammaPDFReal_nonneg hs zero_lt_one x), one_div]

end LagCounter
