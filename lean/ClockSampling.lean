import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

namespace BernoulliClock

private theorem ratio_step (m k j : ℕ) :
    (k.choose (j + 1) : ℝ) / m.choose (j + 1) =
      (k.choose j : ℝ) / m.choose j * ((↑(k - j) : ℝ) / ↑(m - j)) := by
  have step (n : ℕ) : (n.choose (j + 1) : ℝ) * (↑j + 1) =
      (n.choose j : ℝ) * ↑(n - j) := by
    exact_mod_cast Nat.choose_succ_right_eq n j
  rw [← mul_div_mul_right _ _ (show (j : ℝ) + 1 ≠ 0 by positivity),
    step, step, mul_div_mul_comm]

private theorem factor_error {m k j : ℕ} (hk : k ≤ m) (hj : j < m) :
    |(↑(k - j) : ℝ) / ↑(m - j) - (k : ℝ) / m| ≤ (j : ℝ) / m := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt hj
  rw [abs_sub_comm]
  rcases le_total j k with hjk | hkj
  · have hkm : (k : ℝ) ≤ m := by exact_mod_cast hk
    have hdiff : 0 < (m : ℝ) - j := sub_pos.mpr (by exact_mod_cast hj)
    rw [Nat.cast_sub hjk, Nat.cast_sub hj.le]
    have hle : ((k : ℝ) - j) / (m - j : ℝ) ≤ (k : ℝ) / m := by
      apply (div_le_div_iff₀ hdiff hm).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hkm (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    rw [abs_of_nonneg (sub_nonneg.mpr hle), sub_le_comm, ← sub_div]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr (by exact_mod_cast hjk)) hdiff
      (sub_le_self _ (Nat.cast_nonneg _))
  · rw [Nat.sub_eq_zero_of_le hkj, Nat.cast_zero, zero_div, sub_zero, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hkj) hm.le

theorem sampling_error {m k j : ℕ} (hm : 0 < m) (hk : k ≤ m) (hj : j ≤ m) :
    |(k.choose j : ℝ) / m.choose j - ((k : ℝ) / m)^j| ≤ (j : ℝ)^2 / m := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjm : j < m := hj
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    let q := (↑(k - j) : ℝ) / ↑(m - j)
    let p := (k : ℝ) / m
    let r := (k.choose j : ℝ) / m.choose j
    have hq : 0 ≤ q := by unfold q; positivity
    have hq1 : q ≤ 1 := by
      have hpos : (0 : ℝ) < ↑(m - j) := by exact_mod_cast Nat.sub_pos_of_lt hjm
      exact (div_le_one₀ hpos).mpr (by exact_mod_cast Nat.sub_le_sub_right hk j)
    have hp : 0 ≤ p := by unfold p; positivity
    have hp1 : p ≤ 1 := (div_le_one₀ hm').mpr (by exact_mod_cast hk)
    rw [ratio_step, pow_succ, Nat.cast_succ]
    calc
      |r * q - p ^ j * p| = |(r - p ^ j) * q + p ^ j * (q - p)| := by
        congr 1
        ring
      _ ≤ |(r - p ^ j) * q| + |p ^ j * (q - p)| := abs_add_le _ _
      _ ≤ |r - p ^ j| + |q - p| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hq, abs_of_nonneg (pow_nonneg hp j)]
        exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hq1)
          (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hp hp1))
      _ ≤ (j : ℝ)^2 / m + (j : ℝ) / m := add_le_add (ih hjm.le) (factor_error hk hjm)
      _ ≤ ((j : ℝ) + 1)^2 / m := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hm'.le
        linarith [Nat.cast_nonneg j (α := ℝ)]

#print axioms sampling_error

end BernoulliClock
