import ClockAnswer
import Mathlib.Basic.Real.Basic

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace BernoulliClock
open Finset Polynomial

/-- Density of the (k+1)-st order statistic in a uniform sample of size n+1. -/
def basisDensity (n k : ℕ) (x : ℝ) : ℝ :=
  (n+1:ℝ) * ((n.choose k : ℝ) * x^k * (1-x)^(n-k))

def normalized (n : ℕ) (x : ℝ) : ℝ :=
  (Polynomial.bernoulli n).eval₂ (algebraMap ℚ ℝ) x / n.factorial

theorem real_identity (n : ℕ) (x : ℝ) :
    (∑ k ∈ range (n+1), (weight n k : ℝ) * basisDensity n k x) =
      1 - 2^n * normalized n x := by
  have h := congrArg (Polynomial.eval₂RingHom (algebraMap ℚ ℝ) x) (representation n)
  rw [map_sum, map_sub, map_one, map_mul] at h
  have hC (q : ℚ) : eval₂RingHom (algebraMap ℚ ℝ) x (C q) = (q : ℝ) := by
    rw [coe_eval₂RingHom, eval₂_C]
    rfl
  have hX : eval₂RingHom (algebraMap ℚ ℝ) x X = x := by rw [coe_eval₂RingHom, eval₂_X]
  simp only [beta, bernsteinPolynomial, map_mul, map_sub, map_one, map_pow, map_natCast,
    hC, hX] at h
  push_cast at h
  unfold basisDensity normalized
  rw [h, coe_eval₂RingHom]
  ring

/-- The open right endpoint does not make a strictly positive first row possible. -/
theorem forced_zero (u v : ℝ)
    (h : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      u * basisDensity 1 0 x + v * basisDensity 1 1 x = 1 - 2 * normalized 1 x) :
    u = 1 ∧ v = 0 := by
  have eqn (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) := (h x hx).trans
    (show 1 - 2 * normalized 1 x = basisDensity 1 0 x from by
      simpa [sum_range_succ, first_weights.1, first_weights.2] using (real_identity 1 x).symm)
  have h0 := eqn 0 (by norm_num)
  have h1 := eqn (1/2) (by norm_num)
  norm_num [basisDensity] at h0 h1
  constructor <;> linarith

#print axioms basisDensity
#print axioms normalized
#print axioms real_identity
#print axioms forced_zero
end BernoulliClock
