import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace RootLower

theorem lower (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hu : 1 ≤ b) (he : a^2 = b^2-1) (hf : c^2 = b^2+1) (hg : d^2 = b^2+2) :
    2 / 3 * (d^3 - b^3 - c^3 + a^3) < 1/b := by
  have hab : 0 ≤ b - a := by
    by_contra! h
    nlinarith only [he, mul_nonpos_of_nonpos_of_nonneg h.le
      (show 0 ≤ b + a by positivity)]
  have hcb : 0 ≤ c - b := by
    by_contra! h
    nlinarith only [hf, mul_nonpos_of_nonpos_of_nonneg h.le
      (show 0 ≤ c + b by positivity)]
  have hdb : 0 < d - b := by
    by_contra! h
    nlinarith only [hg, mul_nonpos_of_nonpos_of_nonneg h
      (show 0 ≤ d + b by positivity)]
  have h2 : 0 < 2*b - d := by
    by_contra! h
    nlinarith only [hu, hg, sq_nonneg (b - 1), mul_nonpos_of_nonpos_of_nonneg h
      (show 0 ≤ 2*b + d by positivity)]
  let E : ℝ → ℝ := fun t =>
    8*b^3*(t^3-b^3) - 12*b^4*(t^2-b^2) - 3*b^2*(t^2-b^2)^2
  have hE (t : ℝ) : E t = -b^2*(t-b)^3*(3*t+b) := by
    dsimp only [E]
    ring
  have small (t : ℝ) (ht : 0 ≤ t) : b^2*(3*t+b) ≤ (t+b)^3 := by
    nlinarith only [show 0 ≤ t^2*(t+3*b) by positivity]
  have large : (d+b)^3 < 4*b^2*(3*d+b) := by
    have h3 : 0 < 3*b-d := by linarith only [hb, h2]
    nlinarith only [show 0 < b^2*(3*b-d) + d*(2*b-d)*(d+5*b) by positivity]
  have ea : E a ≤ 1 := by
    rw [hE]
    calc
      _ ≤ (a+b)^3*(b-a)^3 := by
        nlinarith only [mul_le_mul_of_nonneg_right (small a ha)
          (show 0 ≤ (b-a)^3 by positivity)]
      _ = 1 := by
        rw [← mul_pow, show (a+b)*(b-a) = 1 by nlinarith only [he]]
        norm_num
  have ec : -1 ≤ E c := by
    rw [hE]
    calc
      (-1 : ℝ) = -((c+b)^3*(c-b)^3) := by
        rw [← mul_pow, show (c+b)*(c-b) = 1 by nlinarith only [hf]]
        norm_num
      _ ≤ _ := by
        nlinarith only [mul_le_mul_of_nonneg_right (small c hc.le)
          (show 0 ≤ (c-b)^3 by positivity)]
  have ed : E d < -2 := by
    rw [hE]
    calc
      _ < -((d+b)^3*(d-b)^3)/4 := by
        nlinarith only [mul_lt_mul_of_pos_right large (show 0 < (d-b)^3 by positivity)]
      _ = -2 := by
        rw [← mul_pow, show (d+b)*(d-b) = 2 by nlinarith only [hg]]
        norm_num
  have hsum : E d - E c + E a < 0 := by linarith only [ed, ec, ea]
  dsimp only [E] at hsum
  rw [show d^2-b^2 = 2 by linarith only [hg],
      show c^2-b^2 = 1 by linarith only [hf],
      show a^2-b^2 = -1 by linarith only [he]] at hsum
  rw [lt_div_iff₀ hb]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 12*b^2 by positivity)
  linarith only [hsum]

end RootLower
