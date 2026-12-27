import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic

/-! Unnormalized lower tail for a sample of size i from population n
with x marked objects, extended to real x. -/
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace HyperMean
open Finset

def fall (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | i+1 => x * fall (x-1) i

def raw (n x : ℝ) (i j : ℕ) : ℝ :=
  ∑ t ∈ range (j+1), (i.choose t : ℝ) * fall x t * fall (n-x) (i-t)

#print axioms fall
#print axioms raw

end HyperMean
