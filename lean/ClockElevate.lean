import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.RingTheory.Polynomial.Bernstein

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace BernoulliClock

open Polynomial

def elevated (n m k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (n + 1), (_root_.bernoulli (n - j) * (n.choose j : ℚ)) *
    ((k.choose j : ℚ) / m.choose j)

private theorem shifted_term {m j : ℕ} (hjm : j ≤ m) (i : ℕ) :
    C (((j + i).choose j : ℚ) / m.choose j) * bernsteinPolynomial ℚ m (j + i) =
      X ^ j * bernsteinPolynomial ℚ (m - j) i := by
  have h : (m.choose j : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hjm).ne'
  have hc : ((j + i).choose j : ℚ) / m.choose j * m.choose (j + i) =
      ((m - j).choose i : ℚ) := by
    rw [div_mul_eq_mul_div, mul_comm, div_eq_iff h, mul_comm _ (m.choose j : ℚ)]
    exact_mod_cast (by
      rw [Nat.choose_mul (Nat.le_add_right j i), Nat.add_sub_cancel_left] :
      m.choose (j + i) * (j + i).choose j = m.choose j * (m - j).choose i)
  rw [bernsteinPolynomial, bernsteinPolynomial, ← C_eq_natCast (R := ℚ) (m.choose (j + i)),
    ← mul_assoc, ← mul_assoc, ← _root_.map_mul, hc, C_eq_natCast, pow_add, ← Nat.sub_sub]
  ac_rfl

private theorem power_expansion {m j : ℕ} (hjm : j ≤ m) :
    (∑ k ∈ Finset.range (m + 1),
      C ((k.choose j : ℚ) / m.choose j) * bernsteinPolynomial ℚ m k) = X ^ j := by
  rw [show m + 1 = j + (m - j + 1) by omega, Finset.sum_range_add,
    Finset.sum_eq_zero (s := Finset.range j) (by
      intro k hk
      simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)]), zero_add]
  simp_rw [shifted_term hjm]
  rw [← Finset.mul_sum, bernsteinPolynomial.sum, mul_one]

theorem elevation {m n : ℕ} (hnm : n ≤ m) :
    (∑ k ∈ Finset.range (m + 1),
      Polynomial.C (elevated n m k) * bernsteinPolynomial ℚ m k) = Polynomial.bernoulli n := by
  simp only [elevated, _root_.map_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Polynomial.bernoulli_def]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm := (Finset.mem_range_succ_iff.mp hj).trans hnm
  rw [← C_mul_X_pow_eq_monomial, ← power_expansion hjm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [_root_.map_mul, mul_assoc]

#print axioms elevated
#print axioms elevation

end BernoulliClock
