import PowersSimon

set_option autoImplicit false
set_option warningAsError true
namespace PowerLaw
open Set MeasureTheory ProbabilityTheory

theorem point_unimodal (c : ℝ) : Unimodal (Measure.dirac c) := by
  refine ⟨c, ?_, ?_⟩
  · have below {t : ℝ} (ht : t < c) : cdf (Measure.dirac c) t = 0 := by
      rw [cdf_eq_real, Measure.dirac_real_apply, indicator_of_notMem (mt mem_Iic.mp ht.not_ge)]
    refine convexOn_iff_slope_mono_adjacent.mpr ⟨convex_Iic _, ?_⟩
    intro x y z _ hz hxy hyz
    have hy := hyz.trans_le (mem_Iic.mp hz)
    rw [below hy, below (hxy.trans hy), sub_self, zero_div, sub_zero]
    exact div_nonneg (cdf_nonneg _ _) (sub_nonneg.mpr hyz.le)
  · refine (concaveOn_const (1 : ℝ) (convex_Ici _)).congr ?_
    intro x hx
    rw [cdf_eq_real, Measure.dirac_real_apply_of_mem (mem_Iic.mpr (mem_Ici.mp hx))]

theorem constant_exception (μ : Measure ℝ) [IsProbabilityMeasure μ] {c : ℝ}
    (hc : ∀ᵐ x ∂μ, x = c) :
    (∀ r : ℝ, Unimodal (μ.map (fun x : ℝ => x ^ r))) ∧ ¬ MSUStar μ := by
  constructor
  · intro r
    have eq : (fun x : ℝ => x ^ r) =ᵐ[μ] (fun _ => c ^ r) :=
      hc.mono fun _ h => congrArg (fun x : ℝ => x ^ r) h
    rw [Measure.map_congr eq, Measure.map_const, measure_univ, one_smul]
    exact point_unimodal _
  · rintro ⟨f, -, -, -, he, -⟩
    have h0 : μ {c} = 0 := by
      rw [he]
      exact withDensity_absolutelyContinuous _ _ (measure_singleton c)
    have hne : ∀ᵐ x ∂μ, x ≠ c := by simpa [ae_iff] using h0
    obtain ⟨_, eq, ne⟩ := (hc.and hne).exists
    exact ne eq

/-- The literal density formulation, including the exceptional laws. -/
theorem powers_classification (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hp : ∀ᵐ x ∂μ, 0 < x) :
    (∀ r : ℝ, Unimodal (μ.map (fun x : ℝ => x ^ r))) ↔
      (∃ c : ℝ, ∀ᵐ x ∂μ, x = c) ∨ MSUStar μ := by
  by_cases hc : ∃ c : ℝ, ∀ᵐ x ∂μ, x = c
  · exact iff_of_true (constant_exception μ hc.choose_spec).1 (.inl hc)
  · rw [or_iff_right hc]
    exact simon_powers μ hp hc
end PowerLaw
