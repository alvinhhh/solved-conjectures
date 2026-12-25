import Mathlib

/-!
# Comparing the Cayley avoidance bounds

The two inputs for the counts are inequalities after division by the factorial
of the length. The combinatorial arguments for these inequalities are external.
All estimates below are exact, including the threshold comparison.
-/

namespace CayleyReversal

/-- The normalized count for multiplicities at most two grows at least this fast.
The prefactor gives a bound valid even at length zero. -/
theorem lower_bound (D : ℕ → ℝ) (h₀ : D 0 = 1) (h₁ : D 1 = 1)
    (step : ∀ i, D (i + 2) = D (i + 1) + D i / 2) (n : ℕ) :
    11 / 15 * (15 / 11 : ℝ) ^ n ≤ D n := by
  let r : ℝ := 15 / 11
  have hr : r ^ 2 ≤ r + 1 / 2 := by norm_num [r]
  have pair : ∀ k : ℕ, 11 / 15 * r ^ k ≤ D k ∧ 11 / 15 * r ^ (k + 1) ≤ D (k + 1) := by
    intro k
    induction k with
    | zero => norm_num [r, h₀, h₁]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      change 11 / 15 * r ^ (k + 2) ≤ D (k + 2)
      rw [step, pow_add, ← mul_assoc]
      calc
        _ ≤ 11 / 15 * r ^ k * (r + 1 / 2) :=
          mul_le_mul_of_nonneg_left hr (by unfold r; positivity)
        _ = 11 / 15 * r ^ (k + 1) + 11 / 15 * r ^ k / 2 := by rw [pow_succ]; ring
        _ ≤ _ := add_le_add ih.2 (div_le_div_of_nonneg_right ih.1 (by norm_num))
  exact (pair n).1

/-- Each block of 32 contributes a factor strictly larger than two. -/
theorem block_estimate : (2 : ℝ) < (45 / 44 : ℝ) ^ 32 := by norm_num

theorem power_estimate (n : ℕ) (hn : 33888 ≤ n) :
    (2 : ℝ) ^ 1059 < (45 / 44 : ℝ) ^ n := by
  calc
    _ < ((45 / 44 : ℝ) ^ 32) ^ 1059 :=
      pow_lt_pow_left₀ block_estimate (by norm_num) (by decide)
    _ = (45 / 44 : ℝ) ^ (32 * 1059) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hn

/-- Strict separation of the two normalized bounds, without dividing by a count. -/
theorem separation (n : ℕ) (hn : 33888 ≤ n) :
    (2 : ℝ) ^ 1058 * (4 / 3) ^ n < 11 / 15 * (15 / 11) ^ n := by
  have h : (2 : ℝ) ^ 1058 < 11 / 15 * (45 / 44 : ℝ) ^ n := by
    calc
      _ < (11 / 15 * 2 : ℝ) * 2 ^ 1058 :=
        lt_mul_of_one_lt_left (by positivity) (by norm_num)
      _ = (11 / 15 : ℝ) * 2 ^ 1059 := by rw [mul_assoc, ← pow_succ']
      _ < _ := mul_lt_mul_of_pos_left (power_estimate n hn) (by norm_num)
  calc
    _ < 11 / 15 * (45 / 44 : ℝ) ^ n * (4 / 3) ^ n :=
      mul_lt_mul_of_pos_right h (by positivity)
    _ = _ := by rw [mul_assoc, ← mul_pow, show (45 / 44 : ℝ) * (4 / 3) = 15 / 11 by norm_num]

/-- For the application, a counts avoiders of 123123 and b counts avoiders of 111234. -/
theorem reversal_of_bounds (n a b : ℕ) (hn : 33888 ≤ n)
    (ha : (a : ℝ) / n.factorial ≤ 2 ^ 1058 * (4 / 3 : ℝ) ^ n)
    (hb : 11 / 15 * (15 / 11 : ℝ) ^ n ≤ (b : ℝ) / n.factorial) :
    a < b := by
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h := (div_lt_div_iff_of_pos_right hfac).mp
    (ha.trans_lt ((separation n hn).trans_le hb))
  exact_mod_cast h

end CayleyReversal

#print axioms CayleyReversal.lower_bound
#print axioms CayleyReversal.block_estimate
#print axioms CayleyReversal.power_estimate
#print axioms CayleyReversal.separation
#print axioms CayleyReversal.reversal_of_bounds
