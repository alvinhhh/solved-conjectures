import PowersAnswer

set_option autoImplicit false
set_option warningAsError true

namespace PowerLaw

open Set MeasureTheory ProbabilityTheory

theorem zero_power (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Unimodal (μ.map (fun x : ℝ => x^(0:ℝ))) := by
  have law : μ.map (fun x : ℝ => x^(0:ℝ)) = Measure.dirac (1 : ℝ) := by
    simp only [Real.rpow_zero, Measure.map_const, measure_univ, one_smul]
  rw [law]
  refine ⟨1, ?_, ?_⟩
  · have below {t : ℝ} (ht : t < 1) : cdf (Measure.dirac (1 : ℝ)) t = 0 := by
      rw [cdf_eq_real, Measure.dirac_real_apply, indicator_of_notMem (mt mem_Iic.mp ht.not_ge)]
    refine convexOn_iff_slope_mono_adjacent.mpr ⟨convex_Iic _, ?_⟩
    intro x y z _ hz hxy hyz
    have hy := hyz.trans_le (mem_Iic.mp hz)
    rw [below hy, below (hxy.trans hy), sub_self, zero_div, sub_zero]
    exact div_nonneg (cdf_nonneg _ _) (sub_nonneg.mpr hyz.le)
  · refine (concaveOn_const (1 : ℝ) (convex_Ici _)).congr ?_
    intro x hx
    rw [cdf_eq_real, Measure.dirac_real_apply_of_mem (mem_Iic.mpr (mem_Ici.mp hx))]

end PowerLaw
