import GossipMulti

/-! A static certificate for a digraph of requests. An arc's color is
the set of sources whose messages it forwards. No times are prescribed. -/
namespace Gossip
namespace Calls
open Relation

abbrev Colors (V A : Type) := V → V → A → Set V

variable {V A : Type}

/-- The subgraph of one color. -/
def layer (E : Network V A) (F : Colors V A) (S : Set V) : Arcs V :=
  fun u v => ∃ a, E u v a ∧ F u v a = S

/-- At a seed, the sender's own message and incoming messages in
properly smaller colors suffice to assemble the indicated set. -/
def seed (E : Network V A) (F : Colors V A) (S : Set V) (u : V) : Prop :=
  ∀ i ∈ S, i = u ∨ ∃ v a, E v u a ∧ i ∈ F v u a ∧ F v u a ⊂ S

/-- Every requested message is delivered. Each sending vertex can be
fed from some seed using only arcs of the color it is to transmit. -/
structure Certificate (E : Network V A) (R : Arcs V) (F : Colors V A) : Prop where
  delivered : ∀ i z, R i z → i = z ∨ ∃ u a, E u z a ∧ i ∈ F u z a
  rooted : ∀ u v a, E u v a →
    ∃ z, seed E F (F u v a) z ∧ ReflTransGen (layer E F (F u v a)) z u

def sources (R : Arcs V) : Set V := {i | ∃ z, R i z}

private def before (R : Arcs V) (E : Network V A) (L : Times V A) (x : V) (n : ℕ) : Set V :=
  {i | i ∈ sources R ∧ Knows E L i x n}

/-- Give each call the knowledge of the requested sources of its sender just before the call. -/
def payload (R : Arcs V) (E : Network V A) (L : Times V A) : Colors V A :=
  fun u v a => before R E L u (L u v a)

private theorem root_before (R : Arcs V) (E : Network V A) (L : Times V A) (n : ℕ) (x : V) :
    ∃ z, seed E (payload R E L) (before R E L x n) z ∧
      ReflTransGen (layer E (payload R E L) (before R E L x n)) z x := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases old : ∃ y a, E y x a ∧ L y x a < n ∧ payload R E L y x a = before R E L x n
    · obtain ⟨y,a,e,hl,same⟩ := old
      obtain ⟨z,hz,walk⟩ := ih _ hl y
      change before R E L y (L y x a) = _ at same
      rw [same] at hz walk
      exact ⟨z,hz,.tail walk ⟨a,e,same⟩⟩
    · refine ⟨x, ?_, .refl⟩
      intro i hi
      obtain ⟨source,hi⟩ := hi
      cases hi with
      | initial => exact Or.inl rfl
      | @accept y _ _ a e lt past =>
        have sub : payload R E L y x a ⊆ before R E L x n :=
          fun _ h => ⟨h.1,Knows.accept e lt h.2⟩
        exact Or.inr ⟨y,a,e,⟨source,past⟩,sub,
          fun back => old ⟨y,a,e,lt,Set.Subset.antisymm sub back⟩⟩

theorem extract {E : Network V A} {R : Arcs V} (L : Times V A)
    (h : ∀ i z, R i z → ∃ n, Knows E L i z n) :
    Certificate E R (payload R E L) := by
  constructor
  · intro i z r
    obtain ⟨_,p⟩ := h i z r
    cases p with
    | initial => exact Or.inl rfl
    | accept e _ k => exact Or.inr ⟨_,_,e,⟨z,r⟩,k⟩
  · exact fun u v a _ => root_before R E L (L u v a) u

/-- Each vertex sends a chain of sets. -/
def Nested (F : Colors V A) : Prop :=
  ∀ u v w a b, F u v a ⊆ F u w b ∨ F u w b ⊆ F u v a

theorem payload_sources (R : Arcs V) (E : Network V A) (L : Times V A) (u v : V) (a : A) :
    payload R E L u v a ⊆ sources R := fun _ h => h.1

theorem payload_nested (R : Arcs V) (E : Network V A) (L : Times V A) :
    Nested (payload R E L) := by
  have mono (v : V) {m n : ℕ} (le : m ≤ n) : before R E L v m ⊆ before R E L v n := by
    rintro i ⟨hi,kn⟩
    refine ⟨hi,?_⟩
    cases kn with
    | initial => exact .initial _
    | accept e lt h => exact .accept e (Nat.lt_of_lt_of_le lt le) h
  intro u v w a b
  rcases Nat.le_total (L u v a) (L u w b) with h | h
  · exact Or.inl (mono u h)
  · exact Or.inr (mono u h)

end Calls
end Gossip

#print axioms Gossip.Calls.Colors
#print axioms Gossip.Calls.layer
#print axioms Gossip.Calls.seed
#print axioms Gossip.Calls.Certificate
#print axioms Gossip.Calls.sources
#print axioms Gossip.Calls.payload
#print axioms Gossip.Calls.extract
#print axioms Gossip.Calls.Nested
#print axioms Gossip.Calls.payload_sources
#print axioms Gossip.Calls.payload_nested
