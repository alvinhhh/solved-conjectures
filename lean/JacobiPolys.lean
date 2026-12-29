import JacobiBounds
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases

/-! The monic polynomials and their actual weighted moments. -/

noncomputable section
open Polynomial Set MeasureTheory

namespace JacobiCritical

def rho (b : ℝ) : ℝ[X] := X^2 + C b

theorem denominator {b : ℝ} (hb : 0 < b) :
    (rho b).natDegree = 2 ∧ ∀ x : ℝ, 0 < (rho b).eval x := by
  constructor
  · unfold rho
    compute_degree!
  · intro x
    simp only [rho, eval_add, eval_pow, eval_X, eval_C]
    positivity

/-- Monic Legendre polynomial of degree seven plus c times the one of degree five. -/
def P (c : ℝ) : ℝ[X] :=
  X^7 + C (-21/13+c) * X^5 + C (105/143-10/9*c) * X^3 + C (-35/429+5/21*c) * X

def Q (c d : ℝ) : ℝ[X] := P (56/30*c) + C d

/-- The Jacobi differential operator with both exponents zero. -/
def jacobi (q : ℝ[X]) : ℝ[X] := derivative ((1-X^2)*derivative q)

theorem ordinary_degree (c : ℝ) : (P c).Monic ∧ (P c).natDegree = 7 := by
  unfold P
  constructor
  · monicity!
  · compute_degree!

theorem differential_degree (c d : ℝ) :
    (Q c d).Monic ∧ (Q c d).natDegree = 7 ∧ (Q c d).eval 0 = d := by
  unfold Q P
  refine ⟨?_, ?_, ?_⟩
  · monicity!
  · compute_degree!
  · simp

theorem operator_equation (c d : ℝ) : jacobi (Q c d) = C (-56) * P c := by
  apply Polynomial.funext
  intro x
  norm_num [jacobi, Q, P, derivative_add, derivative_mul, derivative_C_mul_X_pow,
    derivative_X_pow, derivative_C_mul_X, derivative_C_mul]
  ring

theorem critical_equation (c d x : ℝ) :
    (derivative (Q c d)).eval x = cubic c (x^2) := by
  norm_num [Q, P, cubic, derivative_add, derivative_C_mul_X_pow, derivative_X_pow,
    derivative_C_mul_X, derivative_C_mul]
  ring

private def test (b c : ℝ) (k : ℕ) : ℝ :=
  moment b (k+7) + (-21/13+c) * moment b (k+5) +
    (105/143-10/9*c) * moment b (k+3) + (-35/429+5/21*c) * moment b (k+1)

private theorem test_eval {b : ℝ} (hb : 0 < b) (c : ℝ) (k : ℕ) :
    (∫ x in (-1:ℝ)..1, (P c).eval x * x^k / (x^2+b)) = test b c k := by
  let f (j : ℕ) := fun x : ℝ => x^j / (x^2+b)
  have h (j : ℕ) : IntervalIntegrable (f j) volume (-1 : ℝ) 1 := integrable_monomial hb j _ _
  have h5 := (h (k+5)).const_mul (-21/13+c)
  have h3 := (h (k+3)).const_mul (105/143-10/9*c)
  have h1 := (h (k+1)).const_mul (-35/429+5/21*c)
  unfold test moment
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (h (k+7)) h5,
    ← intervalIntegral.integral_add ((h (k+7)).add h5) h3,
    ← intervalIntegral.integral_add (((h (k+7)).add h5).add h3) h1]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [f, P, eval_add, eval_mul, eval_pow, eval_C, eval_X, pow_add]
  ring

private theorem test_step {b : ℝ} (hb : 0 < b) (c : ℝ) {k : ℕ} (hk : k ≤ 4) :
    test b c (k+2) + b * test b c k = 0 := by
  let m (j : ℕ) := ((1:ℝ) ^ (j+1) - (-1:ℝ) ^ (j+1)) / (j+1 : ℝ)
  calc
    _ = m (k+7) + (-21/13+c)*m (k+5) + (105/143-10/9*c)*m (k+3) +
        (-35/429+5/21*c)*m (k+1) := by
      unfold test m
      rw [← moment_step hb (k+7), ← moment_step hb (k+5),
        ← moment_step hb (k+3), ← moment_step hb (k+1)]
      ring
    _ = 0 := by interval_cases k <;> norm_num [m] <;> ring

private theorem test_vanish {b c : ℝ} (hb : 0 < b) (he : J7 b + c * J5 b = 0)
    (k : ℕ) (hk : k < 7) : test b c k = 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      unfold test
      rw [moment_odd (show Odd (0+7 : ℕ) from ⟨3, rfl⟩),
        moment_odd (show Odd (0+5 : ℕ) from ⟨2, rfl⟩),
        moment_odd (show Odd (0+3 : ℕ) from ⟨1, rfl⟩),
        moment_odd (show Odd (0+1 : ℕ) from ⟨0, rfl⟩)]
      ring
    | 1 =>
      norm_num [test]
      unfold J7 J5 at he
      linarith only [he]
    | k+2 =>
      have h := test_step hb c (k := k) (by omega)
      rw [ih k (by omega) (by omega), mul_zero, add_zero] at h
      exact h

theorem orthogonal {b c : ℝ} (hb : 0 < b) (he : J7 b + c * J5 b = 0)
    (k : ℕ) (hk : k < 7) :
    (∫ x in (-1:ℝ)..1, (P c).eval x * x^k / (x^2+b)) = 0 :=
  (test_eval hb c k).trans (test_vanish hb he k hk)

theorem differential_orthogonal {b c : ℝ} (hb : 0 < b) (he : J7 b + c * J5 b = 0)
    (d : ℝ) (k : ℕ) (hk : k < 7) :
    (∫ x in (-1:ℝ)..1, (jacobi (Q c d)).eval x * x^k / (x^2+b)) = 0 := by
  rw [operator_equation]
  calc
    _ = (-56:ℝ) * ∫ x in (-1:ℝ)..1, (P c).eval x * x^k / (x^2+b) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      simp only [eval_mul, eval_C]
      ring
    _ = 0 := by rw [orthogonal hb he k hk, mul_zero]

#print axioms rho
#print axioms denominator
#print axioms P
#print axioms Q
#print axioms jacobi
#print axioms ordinary_degree
#print axioms differential_degree
#print axioms operator_equation
#print axioms critical_equation
#print axioms orthogonal
#print axioms differential_orthogonal

end JacobiCritical
