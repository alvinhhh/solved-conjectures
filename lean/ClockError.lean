import ClockZeta
import ClockElevate
import ClockSampling
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false
set_option warningAsError true

namespace BernoulliClock

private theorem scale_term {n j : ℕ} (hj : j ≤ n) (b e : ℝ) :
    (2 * Real.pi)^n * (b * (n.choose j : ℝ) * e / n.factorial) =
      ((2 * Real.pi)^(n - j) * b / (n - j).factorial) *
        ((2 * Real.pi)^j / j.factorial) * e := by
  have hc : (n.choose j : ℝ) * j.factorial * (n - j).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have hne : (n.choose j : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hj
  have hp : (2 * Real.pi)^n = (2 * Real.pi)^(n - j) * (2 * Real.pi)^j := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  rw [hp, ← hc, mul_assoc (n.choose j : ℝ), mul_comm b (n.choose j : ℝ),
    mul_assoc (n.choose j : ℝ) b e, mul_div_mul_left _ _ hne]
  ring

theorem coefficient_error {m n k : ℕ} (hm : 0 < m) (hnm : n ≤ m) (hk : k ≤ m) :
    |(2 * Real.pi)^n * ((elevated n m k : ℝ) / n.factorial -
      (Polynomial.bernoulli n).eval₂ (algebraMap ℚ ℝ) ((k : ℝ) / m) / n.factorial)| ≤
      (∑ j ∈ Finset.range (n + 1), 4 * (2 * Real.pi)^j / j.factorial * (j : ℝ)^2) / m := by
  have hcast (q : ℚ) : algebraMap ℚ ℝ q = (q : ℝ) := rfl
  simp only [elevated, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast,
    Polynomial.bernoulli_def, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial,
    hcast]
  rw [← sub_div, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hjn := Finset.mem_range_succ_iff.mp hj
  have hp : 0 ≤ (2 * Real.pi)^j / j.factorial := by positivity
  rw [← mul_sub, scale_term hjn, abs_mul, abs_mul, abs_of_nonneg hp]
  calc
    _ ≤ 4 * ((2 * Real.pi)^j / j.factorial) * ((j : ℝ)^2 / m) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (scaled_bernoulli_bound (n - j)) hp)
        (sampling_error hm hk (hjn.trans hnm)) (abs_nonneg _) (by positivity)
    _ = _ := by ring

#print axioms coefficient_error

end BernoulliClock
