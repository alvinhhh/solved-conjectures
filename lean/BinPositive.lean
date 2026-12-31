import BinSecond
import BinCompare
import BinReserve

namespace BinPositive

open BinShape

theorem pos {s t n : ℝ} (hs : 0 < s) (ht : 0 < t) (hn : s < n) (h1 : 1 ≤ n) :
    0 < deriv (deriv (g s t)) n := by
  have hn0 := hs.trans hn
  have hb := sub_pos.mpr hn
  have he : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  have hu : 0 < u s t n := mul_pos (div_pos hs hn0) he
  have ha : 0 < 1 + u s t n := add_pos one_pos hu
  have hw : 0 < w s t n := div_pos hu ha
  have hlog : Real.log (1 + u s t n) < t := by
    apply Real.exp_lt_exp.mp
    rw [Real.exp_log ha]
    have hsmall : u s t n < Real.exp t - 1 :=
      mul_lt_of_lt_one_left he ((div_lt_one hn0).mpr hn)
    linarith
  have hL : 0 ≤ ell s t n := by
    have hbound := Real.log_le_sub_one_of_pos (inv_pos.mpr ha)
    rw [Real.log_inv] at hbound
    have hsum : w s t n + (1 + u s t n)⁻¹ = 1 := by
      unfold w
      rw [← one_div, ← add_div, add_comm (u s t n) 1, div_self ha.ne']
    unfold ell
    linarith
  have hc : w s t n < t - ell s t n := by
    unfold ell
    linarith
  have hy := mul_pos hb (hw.trans hc)
  have hd := mul_nonneg hb.le hL
  have hnum := mul_nonneg (sq_nonneg (n-s)) (sq_nonneg (w s t n))
  have hE := div_nonneg hnum hn0.le
  have hupper : (n-s)^2 * w s t n ^ 2 / n ≤ ((n-s)*(t-ell s t n))^2 := by
    refine (div_le_self hnum h1).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_le_sq₀ hw.le (hw.trans hc).le |>.mpr hc.le)
      (sq_nonneg _)
  have hcmp := BinCompare.compareExp hy.le hd hE hupper (BinReserve.reserve hs ht hn)
  rw [show (n-s)*(t-ell s t n) + (n-s)*ell s t n = (n-s)*t by ring] at hcmp
  have hfactor :
      h s t n * Real.exp (n*Real.log (1+u s t n) - s*t) = f s t n := by
    unfold h f
    rw [← Real.exp_add]
    congr 1
    ring
  have hh : 0 < h s t n := Real.exp_pos _
  have hstrict := mul_lt_mul_of_pos_left hcmp hh
  rw [← mul_assoc, hfactor] at hstrict
  have hcurv := sub_pos.mpr hstrict
  rw [← BinSecond.curvature (s := s) (t := t) (n := n) hs ht hn] at hcurv
  exact pos_of_mul_pos_right hcurv (pow_nonneg hb.le 3)

end BinPositive
