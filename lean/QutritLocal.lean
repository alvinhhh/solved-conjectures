import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Qutrit

def correction (y : ℝ) : ℝ :=
  let r := (y - 1) / (y + 1)
  2 * (r + r ^ 3 / 3 + r ^ 5 / 5 + r ^ 7 / 7)

theorem log_correction {y : ℝ} (hy : 995 / 1000 ≤ y) (hz : y ≤ 1005 / 1000) :
    |Real.log y - correction y| ≤ 1 / 10 ^ 20 := by
  let x := (y - 1) / (y + 1)
  have hd : 0 < y + 1 := by linarith
  have hx : |x| ≤ 3 / 1000 := by
    apply abs_le.mpr
    constructor
    · apply (le_div_iff₀ hd).mpr
      linarith
    · apply (div_le_iff₀ hd).mpr
      linarith
  have hx' : |x| < 1 := hx.trans_lt (by norm_num)
  have hid : (1 + x) / (1 - x) = y := by
    apply (div_eq_iff (sub_pos.mpr (abs_lt.mp hx').2).ne').mpr
    dsimp [x]
    field_simp
    ring
  have hx2 : x ^ 2 ≤ (3 / 1000 : ℝ) ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have htail : |x| ^ 9 / (1 - x ^ 2) ≤ 1 / (2 * 10 ^ 20) := by
    calc
      _ ≤ (3 / 1000 : ℝ) ^ 9 / (1 - (3 / 1000 : ℝ) ^ 2) :=
        div_le_div₀ (by norm_num) (pow_le_pow_left₀ (abs_nonneg x) hx 9)
          (by norm_num) (sub_le_sub_left hx2 1)
      _ ≤ _ := by norm_num
  have h := (Real.sum_range_sub_log_div_le hx' 4).trans htail
  rw [hid, abs_le] at h
  norm_num [Finset.sum_range_succ] at h
  change |Real.log y - 2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7)| ≤ 1 / 10 ^ 20
  exact abs_le.mpr ⟨by linarith only [h.1], by linarith only [h.2]⟩

end Qutrit
