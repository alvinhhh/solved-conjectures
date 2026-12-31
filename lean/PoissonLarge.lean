import PoissonAtom
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace PoissonLarge

open PoissonAtom

theorem log_zero : Real.log ((1/97:ℝ) / pois 96 0) < 96 := by
  rw [pois, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one, div_one,
    Real.log_div (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  linarith [Real.log_neg (show (0:ℝ) < 1/97 by norm_num)
    (show (1:ℝ)/97 < 1 by norm_num)]

theorem log_bound : Real.log ((96/97:ℝ) / pois 96 97) < 7 := by
  have h97 : (97 : ℕ).factorial =
      96192759682482119853328425949563698712343813919172976158104477319333745612481875498805879175589072651261284189679678167647067832320000000000000000000000 := by
    decide
  have hfac : 0 < ((97:ℕ).factorial : ℝ) := by positivity
  have hn : 0 < (96:ℝ)^97 / (97:ℕ).factorial := by positivity
  have hlog : 89 < Real.log ((96:ℝ)^97 / (97:ℕ).factorial) := by
    apply (Real.lt_log_iff_exp_lt hn).mpr
    calc
      Real.exp 89 = Real.exp 1 ^ 89 := by
        rw [← Real.exp_nat_mul]
        norm_num
      _ ≤ (11/4:ℝ)^89 := pow_le_pow_left₀ (Real.exp_pos _).le
        (le_trans Real.exp_one_lt_d9.le (by norm_num)) _
      _ < _ := by rw [h97]; norm_num
  rw [pois, mul_div_assoc, Real.log_div (by norm_num) (mul_pos (Real.exp_pos _) hn).ne',
      Real.log_mul (Real.exp_pos _).ne' hn.ne', Real.log_exp]
  linarith [Real.log_neg (show (0:ℝ) < 96/97 by norm_num)
    (show (96:ℝ)/97 < 1 by norm_num)]

end PoissonLarge
