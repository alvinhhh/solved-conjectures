import ClockModel

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace BernoulliClock
open Finset Polynomial

private theorem derivative_expansion (a : ℕ → ℚ) (n : ℕ) :
    derivative (∑ k ∈ range (n + 1 + 1), C (a k) * bernsteinPolynomial ℚ (n + 1) k) =
      (n + 1) * ∑ k ∈ range (n + 1), C (a (k + 1) - a k) * bernsteinPolynomial ℚ n k := by
  have shift := sum_range_succ'
    (fun k => C (a k) * ((n + 1 : ℚ[X]) * bernsteinPolynomial ℚ n k)) (n + 1)
  rw [sum_range_succ _ (n + 1), bernsteinPolynomial.eq_zero_of_lt ℚ (Nat.lt_succ_self n),
    mul_zero, mul_zero, add_zero] at shift
  rw [derivative_sum, sum_range_succ', Finset.mul_sum]
  simp only [derivative_C_mul, bernsteinPolynomial.derivative_succ_aux,
    bernsteinPolynomial.derivative_zero, Nat.cast_succ, Nat.add_sub_cancel,
    map_sub, sub_mul, mul_sub, mul_left_comm (n + 1 : ℚ[X]) (C _), Finset.sum_sub_distrib]
  rw [shift]
  ring

private theorem eq_of_derivative_eval_zero {p q : ℚ[X]}
    (hd : derivative p = derivative q) (h0 : p.eval 0 = q.eval 0) : p = q := by
  apply sub_eq_zero.mp
  have h : derivative (p - q) = 0 := by rw [derivative_sub, hd, sub_self]
  rw [eq_C_of_derivative_eq_zero h, coeff_zero_eq_eval_zero, eval_sub, h0, sub_self, map_zero]

theorem expansion (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), Polynomial.C (raw n k) * bernsteinPolynomial ℚ n k) =
      Polynomial.bernoulli n := by
  induction n with
  | zero => simp [raw, bernsteinPolynomial]
  | succ n ih =>
    apply eq_of_derivative_eval_zero
    · rw [derivative_expansion, derivative_bernoulli_add_one]
      simp_rw [raw_step, ih]
    · rw [sum_range_succ', eval_add, eval_finsetSum]
      simp [bernsteinPolynomial.eval_at_0, raw_zero]

#print axioms expansion
end BernoulliClock
