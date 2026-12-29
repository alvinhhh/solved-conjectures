import PowersDensity
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
set_option warningAsError true

namespace PowerLaw

open MeasureTheory Real Set Filter

theorem simon_of_measure (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ → ℝ)
    (hn : ∀ x, 0 ≤ f x) (hm : AEMeasurable f volume)
    (he : μ = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (hc : LC (fun t => f (exp t))) : SimonDensity μ := by
  refine ⟨f, hn, ?_, hc⟩
  intro a b _ hab
  have hmass : μ (Ioc a b) = ∫⁻ x in Ioc a b, ENNReal.ofReal (f x) := by
    rw [he, withDensity_apply _ measurableSet_Ioc]
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc a b)] f := Eventually.of_forall hn
  have hmeas : AEStronglyMeasurable f (volume.restrict (Ioc a b)) :=
    hm.aestronglyMeasurable.restrict
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
    refine ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnonneg).mpr ?_⟩
    rw [← hmass]
    exact measure_lt_top μ _
  · rw [intervalIntegral.integral_of_le hab.le,
      integral_eq_lintegral_of_nonneg_ae hnonneg hmeas, measureReal_def, hmass]

end PowerLaw
