import ElephantInterface

open MeasureTheory ProbabilityTheory
noncomputable section
namespace ElephantMoment

private def term (t : ℝ) (n : ℕ) (x : ℝ) := (t*x)^n / (n.factorial : ℝ)

private lemma series (u : ℝ) :
    HasSum (fun n : ℕ => u^n / (n.factorial : ℝ)) (Real.exp u) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp u

/-- A term in the absolute exponential series is controlled by its two neighbours. -/
private lemma between (t x : ℝ) (n : ℕ) :
    ‖term t (n+1) x‖ ≤ ‖term t n x‖ + ‖term t (n+2) x‖ := by
  have aux (u : ℝ) (k : ℝ) (hk : 0 ≤ k) :
      u / (k+1) ≤ 1 + u^2 / ((k+2)*(k+1)) := by
    field_simp
    nlinarith [sq_nonneg (u - (k+2)/2)]
  have hf : 0 < (n.factorial : ℝ) := by positivity
  have h := mul_le_mul_of_nonneg_left (aux |t*x| n (by positivity))
    (show 0 ≤ |t*x|^n / (n.factorial : ℝ) by positivity)
  simp only [term, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_add, pow_one]
  convert h using 1 <;> field_simp
  all_goals ring

variable {μ : Measure ℝ}

private lemma integral_term (t : ℝ) (n : ℕ) :
    (∫ x, term t n x ∂μ) = t^n * (∫ x, x^n ∂μ) / (n.factorial : ℝ) := by
  simp only [term, mul_pow, integral_div, integral_const_mul]

private lemma even_sum (t : ℝ)
    (he : ∀ n : ℕ, (∫ x, x^(2*n) ∂μ) = normalEven n) :
    HasSum (fun n : ℕ => ∫ x, term t (2*n) x ∂μ) (Real.exp (t^2/2)) := by
  refine (series (t^2/2)).congr_fun fun n => ?_
  rw [integral_term, he, normalEven, div_pow, pow_mul]
  have hf : 0 < ((2*n).factorial : ℝ) := by positivity
  field_simp

theorem mgf_of_moments
    (hint : ∀ n : ℕ, Integrable (fun x => x^n) μ)
    (he : ∀ n : ℕ, (∫ x, x^(2*n) ∂μ) = normalEven n)
    (ho : ∀ n : ℕ, (∫ x, x^(2*n+1) ∂μ) = 0) (t : ℝ) :
    mgf id μ t = Real.exp (t^2/2) := by
  have hi (n : ℕ) : Integrable (term t n) μ := by
    unfold term
    simpa only [mul_pow] using ((hint n).const_mul (t^n)).div_const (n.factorial : ℝ)
  let b (n : ℕ) := ∫ x, ‖term t n x‖ ∂μ
  have hb : Summable (fun n => b (2*n)) := by
    refine (even_sum t he).summable.congr fun n => ?_
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x =>
      (Real.norm_of_nonneg (show 0 ≤ term t (2*n) x from
        div_nonneg (Even.pow_nonneg (even_two_mul n) _) (by positivity))).symm
  have hs : Summable b := by
    apply Summable.even_add_odd hb
    have hb' : Summable (fun n => b (2*n+2)) := by
      simpa only [Function.comp_def, mul_add, mul_one] using
        hb.comp_injective (show Function.Injective (fun n : ℕ => n+1) from Nat.succ_injective)
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _)
      (fun n => ?_) (hb.add hb')
    refine le_trans ?_ (integral_add (hi (2*n)).norm (hi (2*n+2)).norm).le
    exact integral_mono (hi (2*n+1)).norm ((hi _).norm.add (hi _).norm)
      fun x => between t x (2*n)
  have odd : HasSum (fun n : ℕ => ∫ x, term t (2*n+1) x ∂μ) 0 := by
    simp only [integral_term, ho, mul_zero, zero_div]
    exact hasSum_zero
  have total : HasSum (fun n => ∫ x, term t n x ∂μ) (Real.exp (t^2/2) + 0) :=
    HasSum.even_add_odd (even_sum t he) odd
  rw [add_zero] at total
  have eq := (hasSum_integral_of_summable_integral_norm hi hs).unique total
  have exp_eq (x : ℝ) : (∑' i, term t i x) = Real.exp (t*x) := (series _).tsum_eq
  simpa only [exp_eq, mgf, id_eq] using eq

/-- Equality of all moments forces the standard Gaussian law. -/
theorem gaussian_of_moments [IsProbabilityMeasure μ]
    (hint : ∀ n : ℕ, Integrable (fun x => x^n) μ)
    (he : ∀ n : ℕ, (∫ x, x^(2*n) ∂μ) = normalEven n)
    (ho : ∀ n : ℕ, (∫ x, x^(2*n+1) ∂μ) = 0) :
    μ = gaussianReal 0 1 := by
  have hm : mgf id (gaussianReal 0 1) = mgf id μ := by
    funext t
    simp [mgf_id_gaussianReal, mgf_of_moments hint he ho]
  symm
  apply Measure.ext_of_complexMGF_id_eq
  funext z
  exact eqOn_complexMGF_of_mgf hm (show z.re ∈ interior
    (integrableExpSet id (gaussianReal 0 1)) by simp)

/-- Absolute moment formulation for real laws. -/
theorem gaussian_of_absolute_moments [IsProbabilityMeasure μ]
    (hint : ∀ n : ℕ, Integrable (fun x => |x|^n) μ)
    (he : ∀ n : ℕ, (∫ x, x^(2*n) ∂μ) = normalEven n)
    (ho : ∀ n : ℕ, (∫ x, x^(2*n+1) ∂μ) = 0) :
    μ = gaussianReal 0 1 := by
  refine gaussian_of_moments (fun n => ?_) he ho
  rw [← integrable_norm_iff (by fun_prop)]
  simpa only [Real.norm_eq_abs, abs_pow] using hint n

/-- The integer bounds also give absolute moments of every real order p ≥ 0. -/
lemma real_absolute_moments [IsProbabilityMeasure μ]
    (hint : ∀ n : ℕ, Integrable (fun x => x^n) μ)
    (p : ℝ) (hp : 0 ≤ p) : Integrable (fun x => |x|^p) μ := by
  obtain ⟨n, hn⟩ := exists_nat_ge p
  have h : Integrable (fun x => ‖id x‖ ^ (n : ℝ)) μ := by
    simpa only [id_eq, Real.rpow_natCast, norm_pow] using (hint n).norm
  simpa only [id_eq, Real.norm_eq_abs] using
    integrable_norm_rpow_of_le aestronglyMeasurable_id hp (hp.trans hn) hn h

theorem gaussian_of_real_absolute_moments [IsProbabilityMeasure μ]
    (hint : ∀ p : ℝ, 0 ≤ p → Integrable (fun x => |x|^p) μ)
    (he : ∀ n : ℕ, (∫ x, x^(2*n) ∂μ) = normalEven n)
    (ho : ∀ n : ℕ, (∫ x, x^(2*n+1) ∂μ) = 0) :
    μ = gaussianReal 0 1 := by
  refine gaussian_of_absolute_moments (fun n => ?_) he ho
  simpa only [Real.rpow_natCast] using hint (n : ℝ) (by positivity)

end ElephantMoment
