import PowersDensity
import PowersLaw
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace PowerLaw

open MeasureTheory Real Set Filter ProbabilityTheory

private theorem lc_exp_mul {f : ℝ → ℝ} (hf : LC f) (c : ℝ) :
    LC (fun t => exp (c * t) * f t) := by
  intro x y z hxy hyz hx hz
  have fx := (mul_pos_iff_of_pos_left (exp_pos (c * x))).mp hx
  have fz := (mul_pos_iff_of_pos_left (exp_pos (c * z))).mp hz
  obtain ⟨fy, h⟩ := hf x y z hxy hyz fx fz
  refine ⟨mul_pos (exp_pos _) fy, ?_⟩
  rw [log_mul (exp_pos _).ne' fz.ne', log_mul (exp_pos _).ne' fy.ne',
    log_mul (exp_pos _).ne' fx.ne', log_exp, log_exp, log_exp]
  linear_combination h

private theorem log_mass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hp : ∀ᵐ x ∂μ, 0 < x) {a b : ℝ} (hab : a < b) :
    cdf (μ.map log) b - cdf (μ.map log) a = μ.real (Ioc (exp a) (exp b)) := by
  have h := mass_window (μ.map log) a (sub_pos.mpr hab)
  rw [window, add_sub_cancel] at h
  rw [h, measureReal_def, measureReal_def, Measure.map_apply measurable_log measurableSet_Ioc]
  congr 1
  apply measure_congr
  filter_upwards [hp] with x hx
  exact propext (and_congr (lt_log_iff_exp_lt hx) (log_le_iff_le_exp hx))

private theorem exp_interval (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hp : ∀ᵐ x ∂μ, 0 < x) (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) :
    (IntervalIntegrable (fun t => exp t * f (exp t)) volume a b ∧
      (∫ t in a..b, exp t * f (exp t)) = cdf (μ.map log) b - cdf (μ.map log) a) ↔
    (IntervalIntegrable f volume (exp a) (exp b) ∧
      (∫ x in exp a..exp b, f x) = μ.real (Ioc (exp a) (exp b))) := by
  have hi : IntervalIntegrable (fun t => exp t * f (exp t)) volume a b ↔
      IntervalIntegrable f volume (exp a) (exp b) :=
    intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonneg (g := f) (f' := exp)
      continuous_exp.continuousOn (fun t _ => hasDerivAt_exp t) (fun t _ => (exp_pos t).le)
  have he : (∫ t in a..b, exp t * f (exp t)) = ∫ x in exp a..exp b, f x :=
    intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (g := f) (f' := exp)
      continuous_exp.continuousOn (fun t _ => hasDerivAt_exp t) (fun t _ => (exp_pos t).le)
  rw [hi, he, log_mass μ hp hab]

theorem simon_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] (hp : ∀ᵐ x ∂μ, 0 < x) :
    SimonDensity μ ↔ ∃ g : ℝ → ℝ, DensityFor (cdf (μ.map log)) g ∧ LC g := by
  constructor
  · rintro ⟨f, hf, hm, hl⟩
    refine ⟨fun t => exp t * f (exp t), ⟨fun t => mul_nonneg (exp_pos t).le (hf _), ?_⟩, ?_⟩
    · intro a b hab
      exact (exp_interval μ hp f hab).mpr (hm _ _ (exp_pos a) (exp_lt_exp.mpr hab))
    · simpa only [one_mul] using lc_exp_mul hl 1
  · rintro ⟨g, ⟨hg, hm⟩, hl⟩
    let f := fun x : ℝ => if 0 < x then g (log x) / x else 0
    have hfg : (fun t => exp t * f (exp t)) = g := by
      funext t
      simp only [f, ite_eq_left (exp_pos t), log_exp, mul_div_cancel₀ _ (exp_pos t).ne']
    refine ⟨f, ?_, ?_, ?_⟩
    · intro x
      unfold f
      split
      · exact div_nonneg (hg _) (by positivity)
      · exact le_rfl
    · intro a b ha hab
      have h := exp_interval μ hp f (log_lt_log ha hab)
      rw [hfg, exp_log ha, exp_log (ha.trans hab)] at h
      exact h.mp (hm _ _ (log_lt_log ha hab))
    · simpa only [f, ite_eq_left (exp_pos _), log_exp, neg_one_mul, exp_neg, div_eq_inv_mul]
        using lc_exp_mul hl (-1)

end PowerLaw
