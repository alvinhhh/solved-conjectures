import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace LagCounter

theorem logGammaBound {x : ℝ} (hx : x ∈ Set.Icc (1/2 : ℝ) (3/2 : ℝ)) :
    Real.log (1 / ProbabilityTheory.gammaPDFReal (1/100) 1 x) ≤ 7 := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hx.1
  have hs : (0 : ℝ) < 1/100 := by norm_num
  have hg := Real.Gamma_pos_of_pos hs
  have hbound : Real.Gamma (1/100) ≤ 100 := by
    have hc := Real.convexOn_Gamma.2
      (show (1 : ℝ) ∈ Set.Ioi 0 from by norm_num)
      (show (2 : ℝ) ∈ Set.Ioi 0 from by norm_num)
      (by norm_num : (0 : ℝ) ≤ 99/100) hs.le (by norm_num)
    simp only [smul_eq_mul, Real.Gamma_one, Real.Gamma_two] at hc
    rw [show (99/100 : ℝ) * 1 + 1/100 * 2 = 1/100 + 1 by norm_num,
      Real.Gamma_add_one hs.ne'] at hc
    linarith only [hc]
  have hlog : Real.log (Real.Gamma (1/100)) ≤ 5 := by
    apply (Real.log_le_iff_le_exp hg).mpr
    calc
      Real.Gamma (1/100) ≤ 100 := hbound
      _ ≤ (2.7 : ℝ) ^ 5 := by norm_num
      _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num)
        (le_trans (by norm_num) Real.exp_one_gt_d9.le) 5
      _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
  have hp := ProbabilityTheory.gammaPDFReal_pos hs zero_lt_one hx0
  have hr := (Real.rpow_pos_of_pos hx0 (1/100 - 1)).ne'
  have hd := div_ne_zero one_ne_zero hg.ne'
  rw [Real.log_div one_ne_zero hp.ne', ProbabilityTheory.gammaPDFReal, ite_eq_left hx0.le,
    Real.one_rpow, one_mul, Real.log_mul (mul_ne_zero hd hr) (Real.exp_pos _).ne',
    Real.log_mul hd hr, Real.log_div one_ne_zero hg.ne', Real.log_one,
    Real.log_rpow hx0, Real.log_exp]
  linarith only [hlog, Real.log_le_sub_one_of_pos hx0, hx.2]

end LagCounter
