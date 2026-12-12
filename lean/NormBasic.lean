import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-! Infinity lengths of factorizations. The smallest generator is displayed separately. -/
namespace InfinityGap
open Finset
variable {ι : Type*} [Fintype ι]

/-- The part of a factorization supported on the remaining generators. -/
def mass (w z : ι → ℕ) := ∑ i, w i * z i

def size (w : ι → ℕ) := ∑ i, w i

/-- There is a nonnegative integer factorization of x with infinity norm p. -/
def HasLength (a : ℕ) (w : ι → ℕ) (x p : ℕ) : Prop :=
  ∃ (u : ℕ) (z : ι → ℕ), a*u + mass w z = x ∧ u ≤ p ∧
    (∀ i, z i ≤ p) ∧ (u = p ∨ ∃ i, z i = p)

/-- Successive distinct infinity lengths, the smaller being p. -/
def Adjacent (a : ℕ) (w : ι → ℕ) (x p q : ℕ) : Prop :=
  p < q ∧ HasLength a w x p ∧ HasLength a w x q ∧
    ∀ r, p < r → r < q → ¬ HasLength a w x r

def Gap (a : ℕ) (w : ι → ℕ) (x d : ℕ) : Prop :=
  ∃ p, Adjacent a w x p (p+d)

/-- A gap occurs for infinitely many distinct elements exactly when it occurs
above every bound in the natural numbers. -/
def Recurs (a : ℕ) (w : ι → ℕ) (d : ℕ) : Prop :=
  ∀ N : ℕ, ∃ x : ℕ, N ≤ x ∧ Gap a w x d

theorem mass_le {w z : ι → ℕ} {p : ℕ} (h : ∀ i, z i ≤ p) :
    mass w z ≤ size w * p := by
  unfold mass size
  rw [sum_mul]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h i)

theorem term_le_mass (w z : ι → ℕ) (i : ι) :
    w i * z i ≤ mass w z :=
  single_le_sum (f := fun j => w j * z j) (fun _ _ => Nat.zero_le _) (mem_univ i)

end InfinityGap
