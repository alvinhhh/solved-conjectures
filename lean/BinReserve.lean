import BinShape
import BinLog

namespace BinReserve

open BinShape

theorem reserve {s t n : ℝ} (hs : 0 < s) (ht : 0 < t) (hn : s < n) :
    ((n-s)^2 * w s t n ^ 2 / n) / 2 <
      (n*Real.log (1+u s t n) - s*t) - (n-s)*ell s t n := by
  have hn0 : 0 < n := hs.trans hn
  have hb : 0 < n - s := sub_pos.mpr hn
  have hu : 0 < u s t n :=
    mul_pos (div_pos hs hn0) (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht))
  have hu1 : 0 < 1 + u s t n := add_pos one_pos hu
  have hw : 0 < w s t n := div_pos hu hu1
  have hw1 : w s t n < 1 := (div_lt_one hu1).mpr (lt_add_of_pos_left _ one_pos)
  let v := (n-s) * w s t n / s
  have hv : 0 < v := div_pos (mul_pos hb hw) hs
  have hv1 : 0 < 1 + v := add_pos one_pos hv
  have hsv : s * v = (n-s) * w s t n := mul_div_cancel₀ _ hs.ne'
  have hsmall : s * (1 + v) < n := by
    rw [mul_add, mul_one, hsv]
    linarith only [mul_lt_mul_of_pos_left hw1 hb]
  have huw : (1 + u s t n) * w s t n = u s t n := mul_div_cancel₀ _ hu1.ne'
  have hnu : n * u s t n = s * (Real.exp t - 1) := by
    unfold u
    rw [← mul_assoc, mul_div_cancel₀ _ hn0.ne']
  have hprod : (1 + u s t n) * (1 + v) = Real.exp t := by
    apply mul_left_cancel₀ hs.ne'
    calc
      s * ((1 + u s t n) * (1 + v)) =
          s * (1 + u s t n) + (1 + u s t n) * (s * v) := by ring
      _ = s * (1 + u s t n) + (n-s) * ((1 + u s t n) * w s t n) := by
        rw [hsv]
        ring
      _ = s + n * u s t n := by rw [huw]; ring
      _ = s * Real.exp t := by rw [hnu]; ring
  have hlog : Real.log (1 + u s t n) + Real.log (1 + v) = t := by
    rw [← Real.log_mul hu1.ne' hv1.ne', hprod, Real.log_exp]
  calc
    ((n-s)^2 * w s t n ^ 2 / n) / 2 = (s * v)^2 / n / 2 := by
      rw [hsv, mul_pow]
    _ = s * (s * v^2 / (n * 2)) := by rw [div_mul_eq_div_div]; ring
    _ < s * (v^2 / (2 * (1 + v))) := by
      apply mul_lt_mul_of_pos_left _ hs
      apply (div_lt_div_iff₀ (mul_pos hn0 zero_lt_two) (mul_pos zero_lt_two hv1)).mpr
      calc
        s * v^2 * (2 * (1 + v)) = s * (1 + v) * (2 * v^2) := by ring
        _ < n * (2 * v^2) := mul_lt_mul_of_pos_right hsmall (mul_pos zero_lt_two (pow_pos hv 2))
        _ = v^2 * (n * 2) := by ring
    _ ≤ s * (v - Real.log (1 + v)) := mul_le_mul_of_nonneg_left (BinLog.bound hv) hs.le
    _ = (n*Real.log (1+u s t n) - s*t) - (n-s)*ell s t n := by
      unfold ell
      have hst : s * t = s * (Real.log (1 + u s t n) + Real.log (1 + v)) :=
        congrArg (fun z : ℝ => s * z) hlog.symm
      rw [mul_sub s v, hsv, hst]
      ring

end BinReserve
