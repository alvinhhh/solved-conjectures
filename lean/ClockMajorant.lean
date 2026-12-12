import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace BernoulliClock
open Finset

theorem majorant (n : ℕ) :
    (∑ j ∈ range (n+1), 4 * (2 * Real.pi)^j / j.factorial * (j:ℝ)^2)
      ≤ 4 * Real.exp (8 * Real.pi) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.sum_le_exp_of_nonneg (by positivity : (0:ℝ) ≤ 8 * Real.pi) (n+1))
    (by norm_num : (0:ℝ) ≤ 4))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : (j:ℝ) ≤ (2:ℝ)^j := by exact_mod_cast (Nat.lt_two_pow_self (n:=j)).le
  calc
    _ ≤ 4 * (2 * Real.pi)^j / j.factorial * ((2:ℝ)^j)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hj 2) (by positivity)
    _ = _ := by
      rw [show 8 * Real.pi = 2 * Real.pi * 2^2 by ring, mul_pow (2 * Real.pi) (2^2), pow_right_comm]
      ring

#print axioms majorant
end BernoulliClock
