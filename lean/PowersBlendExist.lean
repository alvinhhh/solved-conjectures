import PowersBlend
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace PowerLaw

open Real MeasureTheory Set
open scoped NNReal

theorem blend_exists : ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ TwoUniforms μ := by
  let μ : Measure ℝ :=
    (1 / 2 : ℝ≥0) • volume.restrict (Ioc (0 : ℝ) 1) +
    (1 / 4 : ℝ≥0) • volume.restrict (Ioc (0 : ℝ) 2)
  have mass (s : Set ℝ) (hs : MeasurableSet s) :
      μ.real s = 1 / 2 * volume.real (Ioc 0 1 ∩ s) +
        1 / 4 * volume.real (Ioc 0 2 ∩ s) := by
    unfold μ
    rw [measureReal_add_apply, measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply,
      measureReal_restrict_apply hs, measureReal_restrict_apply hs]
    norm_num [inter_comm s]
  have hμ : IsProbabilityMeasure μ := by
    apply isProbabilityMeasure_iff_real.mpr
    rw [mass univ MeasurableSet.univ]
    norm_num [volume_real_Ioc]
  have lower (t : ℝ) : μ.real (Iic t) = blend t := by
    have scale : max 0 (min 1 (t / 2)) = max 0 (min 2 t) / 2 := by
      rw [← max_div_div_right (by norm_num : (0 : ℝ) ≤ 2),
        ← min_div_div_right (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [mass _ measurableSet_Iic, Ioc_inter_Iic, Ioc_inter_Iic,
      volume_real_Ioc, volume_real_Ioc, sub_zero, sub_zero, max_comm _ 0, max_comm _ 0,
      blend, scale]
    ring
  refine ⟨μ, hμ, ?_, lower, ?_⟩
  · rw [ae_iff]
    simp only [not_lt]
    change μ (Iic 0) = 0
    rw [← measureReal_eq_zero_iff, lower]
    norm_num [blend]
  · intro t
    have ht : μ {t} = 0 := by simp [μ, Measure.add_apply, Measure.smul_apply]
    rw [← measureReal_congr (Ioi_ae_eq_Ici' ht), ← compl_Iic,
      measureReal_compl measurableSet_Iic, probReal_univ, lower]

end PowerLaw
