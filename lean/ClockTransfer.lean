import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.Polynomial.Bernstein

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace BernoulliClock
open Finset Polynomial

/-- For j ≤ m the lowest term is choose(m,j) X^j, so each coefficient determines the next weight. -/
private theorem unique_coefficients {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {m : ℕ} {u v : ℕ → R}
    (h : (∑ j ∈ range (m+1), C (u j) * bernsteinPolynomial R m j) =
      ∑ j ∈ range (m+1), C (v j) * bernsteinPolynomial R m j)
    {k : ℕ} (hk : k ≤ m) : u k = v k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hc := congrArg (fun p : R[X] => p.coeff k) h
    simp only [finsetSum_coeff, coeff_C_mul] at hc
    rw [← sub_eq_zero, ← sum_sub_distrib,
      sum_eq_single_of_mem k (mem_range.mpr (Nat.lt_succ_of_le hk))] at hc
    · have hn : (m.choose k : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
      apply mul_right_cancel₀ hn
      simpa [bernsteinPolynomial, mul_assoc, coeff_X_pow_mul', coeff_zero_eq_eval_zero,
        sub_eq_zero] using hc
    · intro j _ hj
      rcases hj.lt_or_gt with hjk | hkj
      · rw [ih j hjk (hjk.le.trans hk), sub_self]
      · simp [bernsteinPolynomial, mul_assoc, coeff_X_pow_mul', hkj.not_ge]

theorem transfer {m n : ℕ} {u v : ℕ → ℚ}
    (hu : (∑ k ∈ range (m+1), C (u k) * bernsteinPolynomial ℚ m k) = Polynomial.bernoulli n)
    (hv : (∑ k ∈ range (m+1), C (v k) * bernsteinPolynomial ℚ m k) = Polynomial.bernoulli n)
    {k : ℕ} (hk : k ≤ m) : u k = v k :=
  unique_coefficients (hu.trans hv.symm) hk

theorem transfer_real {m : ℕ} {u v : ℕ → ℝ}
    (h : ∀ x ∈ Set.Ioo (0:ℝ) 1,
      (∑ k ∈ range (m+1), u k * ((m.choose k:ℝ) * x^k * (1-x)^(m-k))) =
      ∑ k ∈ range (m+1), v k * ((m.choose k:ℝ) * x^k * (1-x)^(m-k)))
    {k : ℕ} (hk : k ≤ m) : u k = v k := by
  refine unique_coefficients ?_ hk
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.Ioo_infinite (zero_lt_one : (0:ℝ) < 1)).mono ?_
  intro x hx
  simpa only [Set.mem_ofPred_eq, eval_finsetSum, bernsteinPolynomial,
    eval_mul, eval_C, eval_natCast, eval_pow, eval_X, eval_sub, eval_one] using h x hx

#print axioms transfer
#print axioms transfer_real
end BernoulliClock
