import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false
set_option warningAsError true

namespace BernoulliClock

private theorem zeta_bound {n : ℕ} (hn : 2 ≤ n) {s : ℝ}
    (hs : HasSum (fun m : ℕ => 1 / (m : ℝ) ^ n) s) : |s| ≤ 2 := by
  rw [abs_of_nonneg (hs.nonneg fun _ => by positivity)]
  refine (hasSum_le (fun m => ?_) hs hasSum_zeta_two).trans ?_
  · rcases eq_or_ne m 0 with rfl | hm
    · simp [zero_pow (show n ≠ 0 by omega)]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hm' hn)
  · have h := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
    linarith

private theorem scaled_even_bound (k : ℕ) (hk : k ≠ 0) :
    |(2 * Real.pi) ^ (2 * k) * (_root_.bernoulli (2 * k) : ℝ) / (2 * k).factorial| ≤ 4 := by
  have hpow : (2 : ℝ) ^ (2 * k - 1) = (2 : ℝ) ^ (2 * k) / 2 := by
    rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hs := hasSum_zeta_nat hk
  rw [hpow] at hs
  have hs' : HasSum (fun m : ℕ => 1 / (m : ℝ) ^ (2 * k))
      ((-1 : ℝ) ^ (k + 1) *
        ((2 * Real.pi) ^ (2 * k) * (_root_.bernoulli (2 * k) : ℝ) / (2 * k).factorial) / 2) := by
    convert hs using 1
    rw [mul_pow]
    ring
  have hb := zeta_bound (by omega) hs'
  rw [abs_div, abs_mul, abs_neg_one_pow, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hb
  linarith

theorem scaled_bernoulli_bound (n : ℕ) :
    |(2 * Real.pi) ^ n * (_root_.bernoulli n : ℝ) / n.factorial| ≤ 4 := by
  by_cases h0 : n = 0
  · norm_num [h0]
  by_cases h1 : n = 1
  · rw [h1, bernoulli_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    push_cast
    rw [show 2 * Real.pi * (-1 / 2) = -Real.pi by ring, abs_neg, abs_of_pos Real.pi_pos]
    exact Real.pi_lt_four.le
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp he
    exact scaled_even_bound k (by omega)
  · norm_num [bernoulli_eq_zero_of_odd ho (by omega)]

#print axioms scaled_bernoulli_bound

end BernoulliClock
