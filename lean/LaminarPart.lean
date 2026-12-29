import LaminarModel
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Parts of an electorate. The set D bounds the candidates used in a part. -/

noncomputable section
namespace LaminarConsistency
open Finset
open scoped Classical

variable {B C I : Type} [Fintype B] [DecidableEq C]

structure Part (A : B → Finset C) (p : B → ℕ) (k n : ℕ) (D : Finset C) : Prop where
  feasible : Laminar A p k
  voters : pop p = n
  inside : active A p ⊆ D
  used : (active A p).Nonempty

structure Split (A : B → Finset C) (p : B → ℕ) (k n : ℕ) (D : Finset C) : Prop
    extends Part A p k n D where
  different : ¬ unanimous A p

def unitRow [DecidableEq B] (b : B) (n : ℕ) : B → ℕ :=
  fun u => if u = b then n else 0

def rowsOf [DecidableEq B] (T : Finset I) (v : I → B) (n : ℕ) : B → ℕ :=
  ∑ i ∈ T, unitRow (v i) n

theorem active_at {A : B → Finset C} {p : B → ℕ} {c : C} :
    c ∈ active A p ↔ ∃ b, 0 < p b ∧ c ∈ A b := by
  simp [active]

end LaminarConsistency
end
