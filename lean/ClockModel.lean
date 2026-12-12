import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace BernoulliClock
open Finset Polynomial

/-- The triangular table of ordinary Bernstein coefficients of the unnormalized B_n. -/
def raw : ℕ → ℕ → ℚ
  | 0, _ => 1
  | n+1, k => _root_.bernoulli (n+1) + ∑ i ∈ range k, raw n i

theorem raw_zero (n : ℕ) : raw n 0 = _root_.bernoulli n := by
  cases n <;> simp [raw]

theorem raw_step (n k : ℕ) : raw (n+1) (k+1) - raw (n+1) k = raw n k := by
  simp only [raw, sum_range_succ]
  ring

def scaled (n k : ℕ) : ℚ := (2:ℚ)^n * raw n k / n.factorial

def weight (n k : ℕ) : ℚ := (1 - scaled n k) / (n+1 : ℚ)

def beta (n k : ℕ) : ℚ[X] := Polynomial.C (n+1 : ℚ) * bernsteinPolynomial ℚ n k

#print axioms raw
#print axioms raw_zero
#print axioms raw_step
#print axioms scaled
#print axioms weight
#print axioms beta
end BernoulliClock
