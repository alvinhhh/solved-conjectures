import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import ElephantInterpolationDefs

open MeasureTheory Real Set Elephant.Inversion Filter
noncomputable section
namespace Elephant.Interpolation.Lift

def fold (w : ℝ → ℝ) (t : ℝ) := exp (-t) * (w (exp (-t)) + w (-exp (-t)))

variable {w : ℝ → ℝ} {b : ℝ}

theorem fold_int (hi : Integrable w) : Integrable (fold w) := by
  have h := (integrable_comp_exp (fun x => w x + w (-x))).mpr (hi.add hi.comp_neg).integrableOn
  exact h.comp_neg

theorem fold_integral (hi : Integrable w) : (∫ t, fold w t) = ∫ x, w x := by
  have h := integral_comp_exp (fun x => w x + w (-x))
  rw [integral_add hi.integrableOn hi.comp_neg.integrableOn, integral_comp_neg_Ioi, neg_zero,
    ← compl_Ioi, integral_add_compl measurableSet_Ioi hi] at h
  exact (integral_neg_eq_self (fun t => exp t * (w (exp t) + w (-exp t))) volume).trans h

theorem wt_pos (b x : ℝ) : 0 ≤ weight b x := Real.rpow_nonneg (abs_nonneg _) _

theorem wt_exp (b t : ℝ) : weight b (exp (-t)) = exp (b*t) := by
  rw [weight, abs_of_pos (exp_pos _), rpow_def_of_pos (exp_pos _), log_exp]
  congr 1
  ring

theorem fold_bound (w : ℝ → ℝ) (b t : ℝ) :
    |tilt b (fold w) t| ≤ fold (fun x => weight b x * |w x|) t := by
  have h : weight b (-exp (-t)) = exp (b*t) := by
    simpa only [weight, abs_neg] using wt_exp b t
  simp only [tilt, fold, abs_mul, abs_of_pos (exp_pos _), h, wt_exp]
  rw [← mul_add, mul_left_comm (exp (-t))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_add_le _ _)
    (exp_pos _).le) (exp_pos _).le

theorem fold_weighted (hw : Density b w) :
    Weighted b (fold w) ∧ wnorm b (fold w) ≤ cost b w := by
  have hm : Measurable (fold w) := by
    have := hw.meas
    unfold fold
    fun_prop
  have hi := fold_int hw.weighted
  have ht : Integrable (tilt b (fold w)) :=
    hi.mono' (tilt_meas _ hm).aestronglyMeasurable (ae_of_all _ (fold_bound w b))
  refine ⟨⟨hm, ?_, ht⟩, (integral_mono ht.abs hi (fold_bound w b)).trans_eq
    (fold_integral hw.weighted)⟩
  intro t ht
  have h : 1 < |exp (-t)| := by
    rw [abs_of_pos (exp_pos _)]
    exact one_lt_exp_iff.mpr (neg_pos.mpr ht)
  simp [fold, hw.support _ h, hw.support (-exp (-t)) (by rwa [abs_neg])]

theorem pow_int {μ : Measure ℝ} (hi : Integrable w μ)
    (hs : ∀ᵐ x ∂μ, w x ≠ 0 → |x| ≤ 1) (n : ℕ) :
    Integrable (fun x => x^n * w x) μ := by
  refine hi.mono ((measurable_id'.pow_const n).aestronglyMeasurable.mul
    hi.aestronglyMeasurable) ?_
  filter_upwards [hs] with x hx
  by_cases h : w x = 0
  · simp [h]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (hx h))

theorem density_pow_int (hw : Density b w) (n : ℕ) :
    Integrable (fun x => x^n * w x) :=
  pow_int hw.int (ae_of_all _ fun x hx => le_of_not_gt (fun h => hx (hw.support x h))) n

theorem fold_lap (hw : Density b w) (n : ℕ) :
    lap (fold w) ↑(2*n : ℕ) = moment w (2*n) := by
  refine Eq.trans ?_ (fold_integral (density_pow_int hw (2*n)))
  apply integral_congr_ae
  filter_upwards with t
  simp only [tilt, fold, Even.neg_pow (even_two_mul n), ← exp_nat_mul, mul_neg, neg_mul]
  ring

end Elephant.Interpolation.Lift
