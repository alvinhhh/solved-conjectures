import SevenBlockTime

/-! Strict midpoint inequality for the one-parameter mean. -/
namespace SevenCoupons
noncomputable section

def pairDenom (r s : ℝ) : ℝ := r * s * (r + s)

theorem pairDenom_pos (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    0 < pairDenom r s := by
  unfold pairDenom
  positivity

theorem reciprocal_chord (r s t c : ℝ) (hr : 0 < r) (hs : 0 < s)
    (hm : t = (r+s)/2) :
    c/r + c/s - 2 * (c/t) = c * (r-s)^2 / pairDenom r s := by
  subst t
  have h : 0 < r + s := add_pos hr hs
  unfold pairDenom
  field_simp
  ring

theorem mean_curvature (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ha' : a < 1) (hb' : b < 1) :
    12 / pairDenom (1+a) (1+b) ≤ 144 / pairDenom (1+3*a) (1+3*b) := by
  have hr : 0 < 1 + 3*a := by positivity
  have hs : 0 < 1 + 3*b := by positivity
  apply (div_le_div_iff₀ (pairDenom_pos _ _ (by positivity) (by positivity))
    (pairDenom_pos _ _ hr hs)).mpr
  have ht : pairDenom (1+3*a) (1+3*b) ≤ 8 * pairDenom (1+a) (1+b) := by
    calc
      _ ≤ 2*(1+a) * (2*(1+b)) * (2*((1+a)+(1+b))) := by
        unfold pairDenom
        exact mul_le_mul (mul_le_mul (by linarith) (by linarith) hs.le (by positivity))
          (by linarith) (by positivity) (by positivity)
      _ = _ := by unfold pairDenom; ring
  linarith [pairDenom_pos (1+a) (1+b) (by positivity) (by positivity)]

theorem mean_midpoint (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ha' : a < 1) (hb' : b < 1)
    (hne : a ≠ b) : 2 * meanAt ((a+b)/2) < meanAt a + meanAt b := by
  have hv := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hm := reciprocal_chord (1-a) (1-b) (1-(a+b)/2) 1
    (by linarith) (by linarith) (by ring)
  have hr := reciprocal_chord (3+a) (3+b) (3+(a+b)/2) 16
    (by positivity) (by positivity) (by ring)
  have hs := reciprocal_chord (1+3*a) (1+3*b) (1+3*((a+b)/2)) 16
    (by positivity) (by positivity) (by ring)
  have ht := reciprocal_chord (1+a) (1+b) (1+(a+b)/2) 12
    (by positivity) (by positivity) (by ring)
  rw [show 1 * (1-a-(1-b))^2 = (a-b)^2 by ring] at hm
  rw [show 3+a-(3+b) = a-b by ring] at hr
  rw [show 16 * (1+3*a-(1+3*b))^2 = (a-b)^2 * 144 by ring, mul_div_assoc] at hs
  rw [show 12 * (1+a-(1+b))^2 = (a-b)^2 * 12 by ring, mul_div_assoc] at ht
  have hc := mul_le_mul_of_nonneg_left (mean_curvature a b ha hb ha' hb') hv.le
  have hd := div_pos hv (pairDenom_pos (1-a) (1-b) (by linarith) (by linarith))
  have he := div_pos (mul_pos (by norm_num : (0:ℝ) < 16) hv)
    (pairDenom_pos (3+a) (3+b) (by positivity) (by positivity))
  unfold meanAt
  linarith only [hc,hd,he,hm,hr,hs,ht]

end
end SevenCoupons
