import Mathlib.Logic.Relation
import Mathlib.Data.Set.Basic
import Mathlib.Data.Fintype.Basic

/-! Terminal gossip on a finite digraph. Arc labels need not be distinct.
A path visits no vertex twice, and its labels increase strictly. -/
namespace Gossip

abbrev Arcs (V : Type) := V → V → Prop
abbrev Labels (V : Type) := V → V → ℕ

variable {V : Type}

/-- Vertices in seen may not occur. The next label must be at least n. -/
inductive Path (E : Arcs V) (L : Labels V) : List V → ℕ → V → V → Prop where
  | stop {s n a} : a ∉ s → Path E L s n a a
  | step {s n a b z} : a ∉ s → E a b → n ≤ L a b →
      Path E L (a :: s) (L a b + 1) b z → Path E L s n a z

def Connects (E : Arcs V) (L : Labels V) (T : Set V) : Prop :=
  ∀ u ∈ T, ∀ v ∈ T, Path E L [] 0 u v

/-- Two arc-disjoint subnetworks suffice. We need no tree condition
or temporal condition on their paths, and the root may be any vertex. -/
structure Routing (E : Arcs V) (T : Set V) (r : V) (I O : Arcs V) : Prop where
  inward : ∀ u v, I u v → E u v
  outward : ∀ u v, O u v → E u v
  separate : ∀ u v, I u v → O u v → False
  gather : ∀ u ∈ T, Relation.ReflTransGen I u r
  spread : ∀ u ∈ T, Relation.ReflTransGen O r u

def Pivot (E : Arcs V) (T : Set V) : Prop := ∃ r I O, Routing E T r I O

end Gossip

#print axioms Gossip.Arcs
#print axioms Gossip.Labels
#print axioms Gossip.Path
#print axioms Gossip.Connects
#print axioms Gossip.Routing
#print axioms Gossip.Pivot
