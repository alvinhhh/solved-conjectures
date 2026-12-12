import ElephantInterface
import Mathlib.Probability.Independence.Basic

open MeasureTheory ProbabilityTheory
noncomputable section
namespace ElephantMoment

instance sign_probability : IsProbabilityMeasure signLaw where
  measure_univ := by simp [signLaw, ENNReal.inv_two_add_inv_two]

theorem sign_plus : signLaw {1} = (2 : ENNReal)⁻¹ := by
  norm_num [signLaw, Pi.single_apply]
theorem sign_minus : signLaw {-1} = (2 : ENNReal)⁻¹ := by
  norm_num [signLaw, Pi.single_apply]

private lemma half_integrable (a : ℝ) (n : ℕ) :
    Integrable (fun x : ℝ => x^n) ((2 : ENNReal)⁻¹ • Measure.dirac a) :=
  (integrable_dirac (by simp)).smul_measure (by simp)

lemma sign_moment (n : ℕ) : (∫ x, x^n ∂signLaw) = 2⁻¹ + 2⁻¹ * (-1 : ℝ)^n := by
  rw [signLaw, integral_add_measure (half_integrable _ _) (half_integrable _ _)]
  simp [integral_smul_measure]

lemma sign_even (n : ℕ) : (∫ x, x^(2*n) ∂signLaw) = 1 := by
  rw [sign_moment, pow_mul]
  norm_num

lemma sign_odd (n : ℕ) : (∫ x, x^(2*n+1) ∂signLaw) = 0 := by
  rw [sign_moment, pow_succ, pow_mul]
  norm_num

variable {U V Y : Measure ℝ} [IsProbabilityMeasure U] [IsProbabilityMeasure V]
  [IsProbabilityMeasure Y] {ρ : ℝ}

lemma measurable_amplitude (ρ : ℝ) : Measurable (amplitude ρ) := by
  unfold amplitude
  fun_prop

instance xi_probability : IsProbabilityMeasure (xiLaw Y ρ) := by
  unfold xiLaw
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.mul ((measurable_amplitude ρ).comp measurable_snd)).aemeasurable).mpr
      inferInstance

instance product_probability : IsProbabilityMeasure (productLaw U V) := by
  unfold productLaw
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.mul measurable_snd).aemeasurable).mpr inferInstance

lemma sign_amplitude_independent (Y : Measure ℝ) [IsProbabilityMeasure Y] (ρ : ℝ) :
    IndepFun Prod.fst (fun z => amplitude ρ z.2) (signLaw.prod Y) :=
  indepFun_prod measurable_id (measurable_amplitude ρ)

lemma coords_independent (U V : Measure ℝ) [IsProbabilityMeasure U] [IsProbabilityMeasure V] :
    IndepFun Prod.fst Prod.snd (U.prod V) :=
  indepFun_prod measurable_id measurable_id

private lemma mul_map_moment (U V : Measure ℝ) [IsProbabilityMeasure U] [IsProbabilityMeasure V]
    (f : ℝ → ℝ) (hf : Measurable f) (n : ℕ) :
    (∫ x, x^n ∂((U.prod V).map (fun z => z.1 * f z.2))) =
      (∫ x, x^n ∂U) * (∫ x, f x ^ n ∂V) := by
  rw [integral_map (φ := fun z : ℝ × ℝ => z.1 * f z.2) (by fun_prop) (by fun_prop)]
  simp only [mul_pow]
  exact integral_prod_mul (fun x => x^n) (fun x => f x ^ n)

lemma product_moment (U V : Measure ℝ) [IsProbabilityMeasure U] [IsProbabilityMeasure V]
    (n : ℕ) : (∫ x, x^n ∂productLaw U V) = (∫ x, x^n ∂U) * (∫ x, x^n ∂V) :=
  mul_map_moment U V id measurable_id n

lemma xi_even (Y : Measure ℝ) [IsProbabilityMeasure Y] (ρ : ℝ) (n : ℕ) :
    (∫ x, x^(2*n) ∂xiLaw Y ρ) = ∫ y, (amplitude ρ y)^(2*n) ∂Y := by
  rw [xiLaw, mul_map_moment _ _ _ (measurable_amplitude ρ), sign_even, one_mul]

lemma xi_odd (Y : Measure ℝ) [IsProbabilityMeasure Y] (ρ : ℝ) (n : ℕ) :
    (∫ x, x^(2*n+1) ∂xiLaw Y ρ) = 0 := by
  rw [xiLaw, mul_map_moment _ _ _ (measurable_amplitude ρ), sign_odd, zero_mul]

/-- Nonzero even integrals rule out the zero default for divergent integrals.
The even powers also dominate all lower powers on a probability space. -/
lemma powers_integrable (hne : ∀ n : ℕ, (∫ x, x^(2*n) ∂U) ≠ 0) (n : ℕ) :
    Integrable (fun x => x^n) U := by
  have hi := (Integrable.of_integral_ne_zero (hne n)).norm
  simp only [norm_pow] at hi
  rw [← integrable_norm_iff (by fun_prop)]
  simp only [norm_pow]
  exact integrable_norm_pow_of_le aestronglyMeasurable_id (show n ≤ 2*n by omega) hi

end ElephantMoment
