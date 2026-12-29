import QutritLocal
import QutritLogs

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Qutrit

theorem log_six_box :
    (179175946922805499 : ℝ) / 10^17 ≤ Real.log 6 ∧
    Real.log 6 ≤ (179175946922805501 : ℝ) / 10^17 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  constructor
  · exact (show (179175946922805499 : ℝ) / 10^17 ≤
      69314718055994530 / 10^17 + 109861228866810969 / 10^17 by norm_num).trans
      (add_le_add log_two_box.1 log_three_box.1)
  · exact (add_le_add log_two_box.2 log_three_box.2).trans (by norm_num)

/-- Only the right endpoint of the logarithm is needed for the lower estimate.
The approximant itself need not be proved monotone. -/
theorem entropy_lower {x a b d c L : ℝ}
    (hx : x ∈ Set.Icc a b) (ha : 0 < a) (hb : b ≤ 1)
    (hd : 0 < d) (hc : c ≤ Real.log d)
    (hy : 995 / 1000 ≤ d * b) (hz : d * b ≤ 1005 / 1000)
    (hL : L ≤ a * (c - correction (d*b) - 1 / 10^20)) :
    L ≤ -x * Real.log x := by
  have hx0 := ha.trans_le hx.1
  have hb0 := hx0.trans_le hx.2
  have h := (abs_le.mp (log_correction hy hz)).2
  rw [Real.log_mul hd.ne' hb0.ne'] at h
  have hl : c - correction (d*b) - 1 / 10^20 ≤ -Real.log x := by
    have := Real.log_le_log hx0 hx.2
    linarith only [hc, h, this]
  have hn : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx0.le (hx.2.trans hb))
  rw [neg_mul, ← mul_neg]
  exact hL.trans ((mul_le_mul_of_nonneg_left hl ha.le).trans
    (mul_le_mul_of_nonneg_right hx.1 hn))

theorem entropy_upper {x a b d c U : ℝ}
    (hx : x ∈ Set.Icc a b) (ha : 0 < a) (hb : b ≤ 1)
    (hd : 0 < d) (hc : Real.log d ≤ c)
    (hy : 995 / 1000 ≤ d * a) (hz : d * a ≤ 1005 / 1000)
    (hU : b * (c - correction (d*a) + 1 / 10^20) ≤ U) :
    -x * Real.log x ≤ U := by
  have hx0 := ha.trans_le hx.1
  have h := (abs_le.mp (log_correction hy hz)).1
  rw [Real.log_mul hd.ne' ha.ne'] at h
  have hl : -Real.log x ≤ c - correction (d*a) + 1 / 10^20 := by
    have := Real.log_le_log ha hx.1
    linarith only [hc, h, this]
  have hn : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx0.le (hx.2.trans hb))
  rw [neg_mul, ← mul_neg]
  exact (mul_le_mul_of_nonneg_right hx.2 hn).trans
    ((mul_le_mul_of_nonneg_left hl (hx0.le.trans hx.2)).trans hU)

end Qutrit
