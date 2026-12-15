import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin

/-!
Each terminal has a sign and one of three indices. Each internal class has a side,
an index and a type (false for core, true for leaf). Its last coordinate names a copy.
-/
namespace PeripheralCut

open SimpleGraph

abbrev Tag := Bool × Fin 3
abbrev Room := Bool × Fin 3 × Bool
abbrev Vertex (A : Type) := A ⊕ (Room × A)

/-- Positive terminals meet the other two groups, negatives only their own leaves. -/
def near (t : Tag) (r : Room) : Prop :=
  if t.1 then r.2.1 = t.2 ∧ r.2.2 = true else r.2.1 ≠ t.2

def link (r s : Room) : Prop :=
  r.1 = s.1 ∧ ((r.2.2 = false ∧ s.2.2 = false) ∨
    (r.2.1 = s.2.1 ∧ r.2.2 ≠ s.2.2))

variable {A : Type}

def joined (f : A → Tag) : Vertex A → Vertex A → Prop
  | .inl _, .inl _ => False
  | .inl a, .inr (r, _) => near (f a) r
  | .inr (r, _), .inl a => near (f a) r
  | .inr (r, _), .inr (s, _) => link r s

def graph (f : A → Tag) : SimpleGraph (Vertex A) where
  Adj x y := x ≠ y ∧ joined f x y
  symm := by
    constructor
    rintro (x | ⟨r,x⟩) (y | ⟨s,y⟩) ⟨hne,h⟩
    all_goals refine ⟨Ne.symm hne, ?_⟩
    · exact h
    · exact h
    · exact h
    · change link s r
      change link r s at h
      unfold link at *
      grind
  loopless := ⟨fun _ h => h.1 rfl⟩

def remains {V : Type} (G : SimpleGraph V) (D : Finset V) : Prop :=
  (G.induce {v | v ∉ D}).Connected

def connectedAt {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ D : Finset V, D.card < k → remains G D

end PeripheralCut

#print axioms PeripheralCut.Tag
#print axioms PeripheralCut.Room
#print axioms PeripheralCut.Vertex
#print axioms PeripheralCut.near
#print axioms PeripheralCut.link
#print axioms PeripheralCut.joined
#print axioms PeripheralCut.graph
#print axioms PeripheralCut.remains
#print axioms PeripheralCut.connectedAt
