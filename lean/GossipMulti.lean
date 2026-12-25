import GossipModel

/-! Parallel arcs from x to y are distinguished by a third index.
A vertex belongs to at most one position of a path. -/
namespace Gossip
namespace Calls

abbrev Network (V A : Type) := V → V → A → Prop
abbrev Times (V A : Type) := V → V → A → ℕ

variable {V A : Type}

def support (E : Network V A) : Arcs V := fun u v => ∃ a, E u v a

inductive Path (E : Network V A) (L : Times V A) : List V → ℕ → V → V → Prop where
  | stop {s n x} : x ∉ s → Path E L s n x x
  | step {s n x y z a} : x ∉ s → E x y a → n ≤ L x y a →
      Path E L (x :: s) (L x y a + 1) y z → Path E L s n x z

def Connects (E : Network V A) (L : Times V A) (T : Set V) : Prop :=
  ∀ u ∈ T, ∀ v ∈ T, Path E L [] 0 u v

structure Routing (E : Network V A) (T : Set V) (r : V) (I O : Network V A) : Prop where
  inward : ∀ u v a, I u v a → E u v a
  outward : ∀ u v a, O u v a → E u v a
  separate : ∀ u v a, I u v a → O u v a → False
  gather : ∀ u ∈ T, Relation.ReflTransGen (support I) u r
  spread : ∀ u ∈ T, Relation.ReflTransGen (support O) r u

def Pivot (E : Network V A) (T : Set V) : Prop := ∃ r I O, Routing E T r I O

/-- A vertex knows its own secret from the beginning. A call can pass
any secret the sender already knew strictly before that call. -/
inductive Knows (E : Network V A) (L : Times V A) (s : V) : V → ℕ → Prop where
  | initial (n : ℕ) : Knows E L s s n
  | accept {u v n a} : E u v a → L u v a < n → Knows E L s u (L u v a) → Knows E L s v n

end Calls
end Gossip

#print axioms Gossip.Calls.Network
#print axioms Gossip.Calls.Times
#print axioms Gossip.Calls.support
#print axioms Gossip.Calls.Path
#print axioms Gossip.Calls.Connects
#print axioms Gossip.Calls.Routing
#print axioms Gossip.Calls.Pivot
#print axioms Gossip.Calls.Knows
