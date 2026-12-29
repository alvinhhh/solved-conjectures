import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Qutrit

-- Keep one extra decimal place for the sum log 2 + log (3 / 2).
private theorem log_two_tight :
    (693147180559945309 : ℝ) / 10^18 ≤ Real.log 2 ∧
    Real.log 2 ≤ (693147180559945310 : ℝ) / 10^18 := by
  have h := Real.sum_range_sub_log_div_le (x := 1 / 3) (by norm_num) 20
  norm_num1 at h
  obtain ⟨hl, hu⟩ := abs_le.mp h
  constructor
  · linarith only [hl]
  · linarith only [hu]

theorem log_two_box :
    (69314718055994530 : ℝ) / 10^17 ≤ Real.log 2 ∧
    Real.log 2 ≤ (69314718055994531 : ℝ) / 10^17 := by
  constructor
  · exact le_trans (by norm_num) log_two_tight.1
  · exact le_trans log_two_tight.2 (by norm_num)

theorem log_three_box :
    (109861228866810969 : ℝ) / 10^17 ≤ Real.log 3 ∧
    Real.log 3 ≤ (109861228866810970 : ℝ) / 10^17 := by
  have h := Real.sum_range_sub_log_div_le (x := 1 / 5) (by norm_num) 13
  norm_num1 at h
  rw [Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)] at h
  obtain ⟨hl, hu⟩ := abs_le.mp h
  constructor
  · linarith only [hl, log_two_tight.1]
  · linarith only [hu, log_two_tight.2]

end Qutrit
