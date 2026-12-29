import PowersBlend

set_option autoImplicit false
set_option warningAsError true

namespace PowerLaw

open MeasureTheory ProbabilityTheory Set

/-- Taking the square root of the two-uniform mixture destroys unimodality. -/
theorem blend_root (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : TwoUniforms μ) :
    ¬ Unimodal (μ.map (fun x : ℝ => x ^ (1/2 : ℝ))) := by
  have F (t : ℝ) (ht : 0 ≤ t) :
      cdf (μ.map (fun x : ℝ => x ^ (1/2 : ℝ))) t = blend (t ^ 2) := by
    have hm : Measurable (fun x : ℝ => x ^ (1/2 : ℝ)) := measurable_id.pow_const _
    have pre : (fun x : ℝ => x ^ (1/2 : ℝ)) ⁻¹' Iic t = Iic (t ^ 2) := by
      ext x
      simp only [mem_preimage, mem_Iic, ← Real.sqrt_eq_rpow, Real.sqrt_le_iff, ht, true_and]
    rw [cdf_eq_real, ← h.2.1, measureReal_def, measureReal_def,
      Measure.map_apply hm measurableSet_Iic, pre]
  rintro ⟨m, up, down⟩
  rcases le_or_gt (11/10 : ℝ) m with hm | hm
  · have hs := up.slope_mono_adjacent
      (show 9/10 ∈ Iic m from le_trans (by norm_num) hm) hm
      (show (9/10 : ℝ) < 1 by norm_num) (by norm_num)
    rw [F 1 (by norm_num), F (9/10) (by norm_num), F (11/10) (by norm_num)] at hs
    norm_num [blend, min_def, max_def] at hs
  · have hs := down.slope_anti_adjacent hm.le
      (show 13/10 ∈ Ici m from le_trans hm.le (by norm_num))
      (show (11/10 : ℝ) < 12/10 by norm_num) (by norm_num)
    rw [F (13/10) (by norm_num), F (12/10) (by norm_num), F (11/10) (by norm_num)] at hs
    norm_num [blend, min_def, max_def] at hs

end PowerLaw
