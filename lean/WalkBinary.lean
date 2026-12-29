import WalkNetwork
import Mathlib.Data.Nat.Log

/-! Binary length estimates for the error and cost of repeated contraction. -/

namespace WalkExtrema.Graph

def bits (m : ℕ) : ℕ := Nat.log 2 (2 * m + 1) + 1

def steps (m : ℕ) : ℕ := 8 * bits m

lemma binary_error (m : ℕ) :
    7 * ((7 : ℝ) / 8) ^ (steps m) * (2 * (m : ℝ) + 1) ≤ 7 := by
  have hn : 2 * m + 1 ≤ 2 ^ bits m :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 * m + 1)).le
  have hr : 2 * (m : ℝ) + 1 ≤ (2 : ℝ) ^ bits m := by exact_mod_cast hn
  rw [steps, pow_mul, mul_assoc]
  apply mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 7)
  have hp : 0 ≤ (((7 : ℝ) / 8) ^ 8) ^ bits m := by positivity
  refine (mul_le_mul_of_nonneg_left hr hp).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (by norm_num) (by norm_num)

private lemma binary_growth {b : ℕ} (hb : 25 ≤ b) : 1200000 * b ≤ 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b h ih =>
    rw [pow_succ]
    omega

lemma binary_cost {m : ℕ} (hl : 12000000 ≤ m) :
    7 + 16 * (steps m : ℝ) + 58 ≤ (m : ℝ) / 2000 := by
  have hc : (7 + 16 * steps m + 58) * 2000 ≤ m := by
    rw [steps]
    by_cases hb : 25 ≤ bits m
    · have hu : 2 ^ bits m ≤ (2 * m + 1) * 2 := by
        rw [bits, pow_succ]
        exact Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 (Nat.succ_ne_zero (2 * m)))
      have h := (binary_growth hb).trans hu
      omega
    · omega
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2000)).2
  exact_mod_cast hc

end WalkExtrema.Graph
