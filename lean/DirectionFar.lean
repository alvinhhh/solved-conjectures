import DirectionScaled
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CriticalDirection
open Real

private theorem log_bound : log (107/10) ≤ 12/5 := by
  apply (log_le_iff_le_exp (by norm_num)).mpr
  rw [show (12 : ℝ)/5 = (2 : ℕ) * (1 : ℝ) + (4 : ℕ) * (1/10 : ℝ) by norm_num,
    exp_add, exp_nat_mul, exp_nat_mul]
  have h : (2718 : ℝ)/1000 ≤ exp 1 := by linarith only [exp_one_gt_d9]
  refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (by norm_num) h 2)
    (pow_le_pow_left₀ (by norm_num) (add_one_le_exp (1/10)) 4)
    (by positivity) (by positivity))
  norm_num

private theorem rate_bounds {z : ℝ} (hz : 1000000 ≤ z) :
    999999/1000000 ≤ Fp z / F z ∧ Fp z / F z ≤ 1 := by
  have hz' : 0 < z := by linarith
  have he := add_one_le_exp z
  constructor
  · refine le_trans (b := 1 - 1/z) ?_ ?_
    · have hi : 1/z ≤ 1/1000000 := by rw [div_le_div_iff₀ hz' (by norm_num)]; linarith
      linarith
    rw [le_div_iff₀ (F_pos hz')]
    unfold F Fp
    field_simp
    linarith
  · rw [div_le_iff₀ (F_pos hz')]
    unfold F Fp
    field_simp
    linarith

private theorem ratio_bounds {x y : ℝ} (hx : 1000000 ≤ x) (hxy : x < y)
    (hg : y - x ≤ 16) :
    (49999/50000) * exp (y-x) ≤ F y / F x ∧ exp (-(y-x)) ≤ F x / F y := by
  have hx' : 0 < x := by linarith
  have hy := hx'.trans hxy
  have hs := sub_pos.mpr hxy
  constructor
  · have hq : 49999/50000 ≤ x/y := by rw [le_div_iff₀ hy]; linarith
    refine (mul_le_mul_of_nonneg_right hq (exp_pos (y-x)).le).trans ?_
    rw [le_div_iff₀ (F_pos hx')]
    unfold F
    field_simp
    have he : exp (y-x) * exp x = exp y := by rw [← exp_add, sub_add_cancel]
    linarith only [he, one_lt_exp_iff.mpr hs]
  · rw [le_div_iff₀ (F_pos hy)]
    unfold F
    field_simp
    have he : exp (-(y-x)) * exp y = exp x := by rw [← exp_add]; ring_nf
    have h₁ := mul_le_mul_of_nonneg_left (one_sub_le_exp_neg (y-x)) hx'.le
    have h₂ := mul_le_mul_of_nonneg_left (add_one_le_exp x) hs.le
    linarith only [h₁, h₂, congrArg (fun t : ℝ => x * t) he]

private theorem tangent_bounds (s : ℝ) :
    (107/10) * (1 + s - log (107/10)) ≤ exp s ∧
    1 + log (107/10) - s ≤ (107/10) * exp (-s) := by
  have hc : (0 : ℝ) < 107/10 := by norm_num
  constructor
  · have h := add_one_le_exp (s - log (107/10))
    rw [exp_sub, exp_log hc, le_div_iff₀ hc] at h
    linarith
  · have h := add_one_le_exp (log (107/10) + -s)
    rw [exp_add, exp_log hc] at h
    linarith

theorem far_pos {x y : ℝ} (hx : 1000000 ≤ x) (hxy : x < y) (hg : y - x ≤ 16) :
    0 < scaled (107/10) x y := by
  have hx' : 0 < x := by linarith
  have hy := hx'.trans hxy
  obtain ⟨hxl, _⟩ := rate_bounds hx
  obtain ⟨hyl, hyu⟩ := rate_bounds (hx.trans hxy.le)
  have h₁ := mul_le_mul hxl
    (le_add_of_nonneg_right (show 0 ≤ 2/F y from div_nonneg (by norm_num) (F_pos hy).le)
      (a := y-x)) (sub_nonneg.mpr hxy.le) (by linarith)
  have h₂ := mul_le_mul_of_nonneg_left
    (sub_le_self (y-x) (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (F_pos hx').le))
    (show 0 ≤ Fp y / F y by linarith)
  have h₃ := mul_le_mul_of_nonneg_right hyu (sub_nonneg.mpr hxy.le)
  obtain ⟨hr, hi⟩ := ratio_bounds hx hxy hg
  obtain ⟨ht, hu⟩ := tangent_bounds (y-x)
  unfold scaled
  linarith only [log_bound, hg, hr, hi, ht, hu, h₁, h₂, h₃]

#print axioms far_pos
end CriticalDirection
