import ClockSum
import ClockBound
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace BernoulliClock
open Finset Polynomial

private theorem bound_next {n : ℕ} {M : ℚ} (hM : 0 ≤ M)
    (ih : ∀ i ≤ n, |scaled n i| ≤ M) :
    ∀ k ≤ n+1, |scaled (n+1) k| ≤ M := by
  apply mean_bound (by omega : 1 ≤ n+1) _ (scaled_sum (by omega)) hM
  intro i hi
  rw [scaled_step, abs_mul, abs_of_pos (by positivity : 0 < 2 / (n+1:ℚ)),
    Nat.cast_succ, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left (ih i (by omega)) (by positivity)

theorem from_three {n : ℕ} (hn : 3 ≤ n) : ∀ k ≤ n, |scaled n k| ≤ 2/9 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h3 : _root_.bernoulli 3 = 0 :=
      bernoulli_eq_zero_of_odd (by decide) (by decide)
    intro k hk
    interval_cases k <;>
      norm_num [scaled, raw, sum_range_succ, h3, _root_.bernoulli_one,
        _root_.bernoulli_two, Nat.factorial]
  | succ n _ ih => exact bound_next (by norm_num) ih

theorem first_weights : weight 1 0 = 1 ∧ weight 1 1 = 0 := by
  norm_num [weight, scaled, raw, sum_range_succ, _root_.bernoulli_one, Nat.factorial]

theorem sharp_bounds {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n) :
    2/3 ≤ (n+1 : ℚ) * weight n k ∧ (n+1 : ℚ) * weight n k ≤ 5/3 := by
  rw [weight, mul_div_cancel₀ _ (by positivity)]
  rcases hn.eq_or_lt with he|hlt
  · subst n
    interval_cases k <;>
      norm_num [scaled, raw, sum_range_succ, _root_.bernoulli_one,
        _root_.bernoulli_two, Nat.factorial]
  · have hb := abs_le.mp (from_three hlt k hk)
    constructor <;> linarith

theorem sharp_at_two :
    (3:ℚ) * weight 2 0 = 2/3 ∧ (3:ℚ) * weight 2 1 = 5/3 := by
  norm_num [weight, scaled, raw, sum_range_succ, _root_.bernoulli_one,
    _root_.bernoulli_two, Nat.factorial]

theorem positive {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n) : 0 < weight n k := by
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) (sharp_bounds hn hk).1)
    (by positivity)

theorem nonnegative {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) : 0 ≤ weight n k := by
  rcases hn.eq_or_lt with he|hlt
  · subst n
    interval_cases k <;> norm_num [first_weights.1, first_weights.2]
  · exact (positive hlt hk).le

theorem clock {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ range (n+1), C (weight n k) * beta n k) =
       1 - C ((2:ℚ)^n / n.factorial) * Polynomial.bernoulli n ∧
    (∑ k ∈ range (n+1), weight n k) = 1 ∧
    (∀ k ≤ n, 0 ≤ weight n k) ∧
    (∀ k ≤ n, 0 < weight n k ↔ n ≠ 1 ∨ k ≠ 1) := by
  refine ⟨representation n, weight_sum hn, fun _ hk => nonnegative hn hk, ?_⟩
  intro k hk
  rcases hn.eq_or_lt with he|hlt
  · subst n
    interval_cases k <;> norm_num [first_weights.1, first_weights.2]
  · exact iff_of_true (positive hlt hk) (Or.inl (by omega))

#print axioms from_three
#print axioms first_weights
#print axioms sharp_bounds
#print axioms sharp_at_two
#print axioms positive
#print axioms nonnegative
#print axioms clock
end BernoulliClock
