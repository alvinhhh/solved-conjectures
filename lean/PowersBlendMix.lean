import PowersBlend
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
set_option warningAsError true

namespace PowerLaw

open MeasureTheory ProbabilityTheory Set

/-- Mixing the laws of the scaled variables preserves their common mode at zero. -/
theorem product_mode (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hs : ∀ y : ℝ, ConvexOn ℝ (Iic 0) (fun t : ℝ => μ.real {x : ℝ | x*y ≤ t}) ∧
      ConcaveOn ℝ (Ici 0) (fun t : ℝ => μ.real {x : ℝ | x*y ≤ t})) :
    Unimodal (independentProduct μ ν) := by
  let F (t y : ℝ) := μ.real {x : ℝ | x*y ≤ t}
  have hm : Measurable (fun p : ℝ × ℝ => p.1 * p.2) := measurable_fst.mul measurable_snd
  have hsec (t : ℝ) : Measurable (fun y : ℝ => μ {x : ℝ | x*y ≤ t}) :=
    measurable_measure_prodMk_right (μ := μ) (hm measurableSet_Iic)
  have hint (t : ℝ) : Integrable (F t) ν := by
    refine (integrable_const (1 : ℝ)).mono' (hsec t).ennreal_toReal.aestronglyMeasurable ?_
    refine ae_of_all _ fun y => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ F t y from measureReal_nonneg)]
    exact measureReal_le_one
  have hc (t : ℝ) : cdf (independentProduct μ ν) t = ∫ y, F t y ∂ν := by
    unfold independentProduct
    rw [cdf_eq_real, measureReal_def, Measure.map_apply hm measurableSet_Iic,
      Measure.prod_apply_symm (hm measurableSet_Iic)]
    exact (integral_toReal (μ := ν) (hsec t).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top μ _)).symm
  have hmix (s t a b : ℝ) :
      a • cdf (independentProduct μ ν) s + b • cdf (independentProduct μ ν) t =
        ∫ y, a • F s y + b • F t y ∂ν := by
    rw [hc, hc, ← integral_smul, ← integral_smul]
    exact (integral_add ((hint s).smul a) ((hint t).smul b)).symm
  refine ⟨0, ⟨convex_Iic _, ?_⟩, ⟨convex_Ici _, ?_⟩⟩
  · intro s hs₀ t ht₀ a b ha hb hab
    rw [hmix, hc]
    exact integral_mono (hint _) (((hint s).smul a).add ((hint t).smul b))
      fun y => (hs y).1.2 hs₀ ht₀ ha hb hab
  · intro s hs₀ t ht₀ a b ha hb hab
    rw [hmix, hc]
    exact integral_mono (((hint s).smul a).add ((hint t).smul b)) (hint _)
      fun y => (hs y).2.2 hs₀ ht₀ ha hb hab

end PowerLaw
