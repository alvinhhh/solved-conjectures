import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

namespace Energy

abbrev V := (Fin 4 × Fin 4) ⊕ (Fin 3 × Fin 8)

/-- The grid and the three cliques, linked at their zero-labelled vertices.
The middle clique (index 1) links to both outer cliques, as does the grid. -/
def adj : V → V → Prop
  | .inl x, .inl y => x.1 ≠ y.1 ∧ x.2 ≠ y.2
  | .inl x, .inr y => x = (0, 0) ∧ y.2 = 0 ∧ y.1 ≠ 1
  | .inr y, .inl x => x = (0, 0) ∧ y.2 = 0 ∧ y.1 ≠ 1
  | .inr x, .inr y =>
    (x.1 = y.1 ∧ x.2 ≠ y.2) ∨
    (x.2 = 0 ∧ y.2 = 0 ∧ ((x.1 = 1 ∧ y.1 ≠ 1) ∨ (y.1 = 1 ∧ x.1 ≠ 1)))

def graph : SimpleGraph V where
  Adj := adj
  symm := ⟨by
    intro x y
    cases x <;> cases y <;> simp only [adj] <;> intro h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact h.imp (fun h => ⟨h.1.symm, h.2.symm⟩) (fun h => ⟨h.2.1, h.1, h.2.2.symm⟩)⟩
  loopless := ⟨by intro x; cases x <;> simp [adj]⟩

instance instDecidableAdj : DecidableRel graph.Adj := by
  intro x y
  cases x <;> cases y <;> unfold graph <;> simp only [adj] <;> infer_instance

end Energy

#print axioms Energy.V
#print axioms Energy.adj
#print axioms Energy.graph
#print axioms Energy.instDecidableAdj
