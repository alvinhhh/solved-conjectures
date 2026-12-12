import DirectionDensity
import DirectionPolynomial

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CriticalDirection
open Set

private def den (a b : ℕ) (z : ℝ) :=
  b * (z^a - 1) + a * (z^b - 1)

private def num (a b : ℕ) (z : ℝ) :=
  (b:ℝ)^2 * (z^a - 1) + (a:ℝ)^2 * (z^b - 1) - 2*(a:ℝ)*b

private theorem den_pos {z : ℝ} (hz : 1 < z) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    0 < den a b z := by
  have hx := sub_pos.mpr (one_lt_pow₀ hz ha.ne')
  have hy := sub_pos.mpr (one_lt_pow₀ hz hb.ne')
  unfold den
  positivity

private theorem phi_nat {r : ℝ} (hr : 0 < r) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    phi (a*r) (b*r) = r * (num a b (Real.exp r) / den a b (Real.exp r)) := by
  have hd := (den_pos (Real.one_lt_exp_iff.mpr hr) ha hb).ne'
  have hf := (add_pos (F_pos (show 0 < a*r by positivity))
    (F_pos (show 0 < b*r by positivity))).ne'
  rw [phi, ← mul_div_assoc, div_eq_div_iff hf hd]
  simp only [F, Real.exp_nat_mul, num, den]
  field_simp

private theorem printed_comparison {z : ℝ} (hz : 1 < z)
    (hp : 0 < 110*z^52 - 1980*z^42 + 6270*z^32 + 7040*z^31 +
      7680*z^21 - 14190*z^20 - 1920*z^11 - 19780*z^10 + 16770) :
    num 10 20 z / den 10 20 z < num 11 32 z / den 11 32 z := by
  rw [div_lt_div_iff₀ (den_pos hz (by decide) (by decide)) (den_pos hz (by decide) (by decide))]
  norm_num [den, num]
  linarith only [hp]

theorem printed_positive {t : ℝ} (ht : 0 < t) :
    0 < deriv (fun x => density 1 2 x / density (11/10) (32/10) x) t := by
  have hu : (0:ℝ) < 11/10 := by norm_num
  have hv : (0:ℝ) < 32/10 := by norm_num
  rw [(ratio_deriv one_pos zero_lt_two hu hv ht).deriv]
  apply mul_pos (div_pos (div_pos (density_pos one_pos zero_lt_two ht) (density_pos hu hv ht)) ht)
  have hr : 0 < t/10 := by positivity
  have hz := Real.one_lt_exp_iff.mpr hr
  have h₁ := phi_nat hr (a := 10) (b := 20) (by decide) (by decide)
  have h₂ := phi_nat hr (a := 11) (b := 32) (by decide) (by decide)
  apply sub_pos.mpr
  rw [show (1:ℝ)*t = (↑(10:ℕ):ℝ)*(t/10) by norm_num; ring,
    show (2:ℝ)*t = (↑(20:ℕ):ℝ)*(t/10) by norm_num; ring,
    show (11:ℝ)/10*t = (↑(11:ℕ):ℝ)*(t/10) by norm_num; ring,
    show (32:ℝ)/10*t = (↑(32:ℕ):ℝ)*(t/10) by norm_num; ring, h₁, h₂]
  exact mul_lt_mul_of_pos_left (printed_comparison hz (polynomial_pos hz)) hr

theorem printed_strict : StrictMonoOn (fun x => density 1 2 x / density (11/10) (32/10) x)
    (Ioi 0) := by
  have hu : (0:ℝ) < 11/10 := by norm_num
  have hv : (0:ℝ) < 32/10 := by norm_num
  refine strictMonoOn_of_deriv_pos (convex_Ioi _) ?_ ?_
  · exact fun _ ht => (ratio_deriv one_pos zero_lt_two hu hv ht).continuousAt.continuousWithinAt
  · exact fun _ ht => printed_positive (interior_subset ht)

#print axioms printed_positive
#print axioms printed_strict
end CriticalDirection
