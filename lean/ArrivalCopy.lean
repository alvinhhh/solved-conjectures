import ArrivalLayers
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Every ordinary offline matching is copied into the main part. -/
namespace Arrivals
open Finset
open scoped Classical

variable {n d : ℕ} {g : Net (Fin n)}

def expand (d : ℕ) (z : Weights (Fin n)) : Weights (Site n d)
  | .inr (i,a), .inr (j,b) => if a = b then z i j else 0
  | _, _ => 0

theorem expand_binary {z : Weights (Fin n)} (hz : Binary z) :
    Binary (expand d z) := by
  intro x y
  rcases x with x|⟨i,a⟩ <;> rcases y with y|⟨j,b⟩ <;> simp [expand]
  by_cases h : a = b <;> simp [h, hz i j]

private theorem row (z : Weights (Fin n)) (i : Fin n) (a : Pair d) :
    (∑ y, expand d z (.inr (i,a)) y) = ∑ j, z i j := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [expand]

private theorem col (z : Weights (Fin n)) (j : Fin n) (a : Pair d) :
    (∑ x, expand d z x (.inr (j,a))) = ∑ i, z i j := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [expand]

theorem expand_legal {z : Weights (Fin n)} (hz : Legal g z) :
    Legal (board d g) (expand d z) := by
  constructor
  · intro x y
    rcases x with x|⟨i,a⟩ <;> rcases y with y|⟨j,b⟩ <;> simp [expand]
    split <;> simp [hz.pos]
  · intro x y h
    rcases x with x|⟨i,a⟩ <;> rcases y with y|⟨j,b⟩ <;> simp [expand]
    exact fun e => hz.supp i j fun f => h ⟨e,f⟩
  · rintro (x|⟨i,a⟩)
    · simp [expand]
    · rw [row]
      exact hz.row i
  · rintro (y|⟨j,a⟩)
    · simp [expand]
    · rw [col]
      exact hz.col j

theorem expand_mass (z : Weights (Fin n)) :
    mass (expand d z) = (d:ℝ) * d * mass z := by
  unfold mass
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, mul_sum]
  simp only [row]
  simp [expand, Pair]

end Arrivals

#print axioms Arrivals.expand
#print axioms Arrivals.expand_binary
#print axioms Arrivals.expand_legal
#print axioms Arrivals.expand_mass
