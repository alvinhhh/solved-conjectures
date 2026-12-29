import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Set Filter Topology
noncomputable section
namespace YangSharp

/-- The Neuman–Sándor mean on the normalized pair (1,x), with 0 ≤ x < 1. -/
def ns (x : ℝ) : ℝ := (1 - x) / (2 * Real.arsinh ((1 - x) / (1 + x)))

/-- Power mean of (1,x) at positive order p. -/
def power (p x : ℝ) : ℝ := ((1 + x ^ p) / 2) ^ (1 / p)

/-- Best multiplicative constant over unequal positive arguments after normalization. -/
def beta (p : ℝ) : ℝ := sSup ((fun x => ns x / power p x) '' Ioo (0 : ℝ) 1)

def upper (p x : ℝ) : ℝ := beta p * power p x

def endpoint : ℝ := Real.log 2 / Real.log (Real.log (3 + 2 * Real.sqrt 2))

end YangSharp
