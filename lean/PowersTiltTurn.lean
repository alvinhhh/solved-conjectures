import PowersDensity
import PowersMode
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace PowerLaw

open Real Set MeasureTheory

private def axisWeight (r t : ℝ) : ℝ := |r| * exp (r * t)

private theorem weight_pos {r : ℝ} (hr : r ≠ 0) (t : ℝ) : 0 < axisWeight r t :=
  mul_pos (abs_pos.mpr hr) (exp_pos _)

private theorem weight_integral {r : ℝ} (hr : r ≠ 0) (k a b : ℝ) :
    IntervalIntegrable (fun t => k * axisWeight r t) volume a b ∧
    (∫ t in a..b, k * axisWeight r t) = k * (axis r b - axis r a) := by
  have hi : IntervalIntegrable (fun t => k * axisWeight r t) volume a b := by
    apply Continuous.intervalIntegrable
    unfold axisWeight
    fun_prop
  refine ⟨hi, ?_⟩
  rw [mul_sub]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => k * axis r t) (fun t _ => HasDerivAt.const_mul k ?_) hi
  have h := (hasDerivAt_const_mul (x := t) r).exp
  unfold axis
  rcases hr.lt_or_gt with hn | hp
  · simp only [ite_eq_right hn.not_gt, axisWeight, abs_of_neg hn, neg_mul]
    rw [mul_comm r (exp (r * t))]
    exact h.neg
  · simpa only [ite_eq_left hp, axisWeight, abs_of_pos hp, mul_comm (exp (r * t)) r] using h

/-- Strictly ordered weighted averages give strictly ordered interior samples. -/
private theorem samples_of_chords {H g : ℝ → ℝ} (hd : DensityFor H g)
    {r : ℝ} (hr : r ≠ 0) {a b c d : ℝ} (ab : a < b) (cd : c < d)
    (h : chord (axis r) H a b < chord (axis r) H c d) :
    ∃ x ∈ Ioo a b, ∃ y ∈ Ioo c d, g x / axisWeight r x < g y / axisWeight r y := by
  obtain ⟨k, lo, hi⟩ := exists_between h
  have low : ∃ x ∈ Ioo a b, g x / axisWeight r x < k := by
    by_contra! hlow
    obtain ⟨gi, ge⟩ := hd.2 a b ab
    obtain ⟨wi, we⟩ := weight_integral hr k a b
    have le := intervalIntegral.integral_mono_on_of_le_Ioo ab.le wi gi
      (fun x hx => (le_div_iff₀ (weight_pos hr x)).mp (hlow x hx))
    rw [we, ge] at le
    exact lo.not_ge ((le_div_iff₀ (sub_pos.mpr (strict_axis hr ab))).mpr le)
  have high : ∃ y ∈ Ioo c d, k < g y / axisWeight r y := by
    by_contra! hhigh
    obtain ⟨gi, ge⟩ := hd.2 c d cd
    obtain ⟨wi, we⟩ := weight_integral hr k c d
    have le := intervalIntegral.integral_mono_on_of_le_Ioo cd.le gi wi
      (fun y hy => (div_le_iff₀ (weight_pos hr y)).mp (hhigh y hy))
    rw [ge, we] at le
    exact hi.not_ge ((div_le_iff₀ (sub_pos.mpr (strict_axis hr cd))).mpr le)
  obtain ⟨x, hx, xk⟩ := low
  obtain ⟨y, hy, ky⟩ := high
  exact ⟨x, hx, y, hy, xk.trans ky⟩

private theorem tilted_noDip {g : ℝ → ℝ} (hg : ∀ t, 0 ≤ g t) (hl : LC g)
    {r : ℝ} (hr : r ≠ 0) : NoDip (fun t => g t / axisWeight r t) := by
  intro x y z xy yz
  dsimp only
  by_contra! dip
  have ny := div_nonneg (hg y) (weight_pos hr y).le
  have hx := ny.trans_lt dip.1
  have hz := ny.trans_lt dip.2
  have pos (t : ℝ) (ht : 0 < g t / axisWeight r t) : 0 < g t := by
    simpa only [zero_mul] using (lt_div_iff₀ (weight_pos hr t)).mp ht
  obtain ⟨hy, conc⟩ := hl x y z xy yz (pos x hx) (pos z hz)
  have log_tilt (t : ℝ) (ht : 0 < g t) :
      log (g t / axisWeight r t) = log (g t) - (log |r| + r * t) := by
    rw [log_div ht.ne' (weight_pos hr t).ne', axisWeight,
      log_mul (abs_pos.mpr hr).ne' (exp_pos _).ne', log_exp]
  have py := div_pos hy (weight_pos hr y)
  have left := log_lt_log py dip.1
  have right := log_lt_log py dip.2
  rw [log_tilt y hy, log_tilt x (pos x hx)] at left
  rw [log_tilt y hy, log_tilt z (pos z hz)] at right
  linarith only [conc, mul_lt_mul_of_pos_left left (sub_pos.mpr yz),
    mul_lt_mul_of_pos_left right (sub_pos.mpr xy)]

theorem turn_of_density {H g : ℝ → ℝ} (hd : DensityFor H g) (hl : LC g)
    {r : ℝ} (hr : r ≠ 0) : OneTurn (axis r) H := by
  intro a b c d e f ab bc cd de ef drop
  by_contra! rise
  obtain ⟨y, hy, x, hx, yx⟩ := samples_of_chords hd hr bc ab drop
  obtain ⟨z, hz, w, hw, zw⟩ := samples_of_chords hd hr de ef rise
  have xy := hx.2.trans hy.1
  have yz := (hy.2.trans_le cd).trans hz.1
  have zw' := hz.2.trans hw.1
  have nd := tilted_noDip hd.1 hl hr
  rcases le_total (g y / axisWeight r y) (g z / axisWeight r z) with h | h
  · exact (nd x y w xy (yz.trans zw')).elim yx.not_ge (h.trans_lt zw).not_ge
  · exact (nd x z w (xy.trans yz) zw').elim (h.trans_lt yx).not_ge zw.not_ge

end PowerLaw
