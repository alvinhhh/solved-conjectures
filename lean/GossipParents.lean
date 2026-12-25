import GossipColors
import GossipDistance

/-! Select at most one incoming arc of each color per vertex. -/
namespace Gossip
namespace Calls
open Relation

variable {V A : Type} {E H : Network V A} {R : Arcs V} {F : Colors V A}

def fed (E : Network V A) (F : Colors V A) (S : Set V) (v : V) : Prop :=
  ∃ z, seed E F S z ∧ ReflTransGen (layer E F S) z v

/-- A subnetwork keeping a parent at precisely the fed non-seeds. -/
structure Choice (E H : Network V A) (F : Colors V A) (d : Set V → V → ℕ) : Prop where
  sub : ∀ u v a, H u v a → E u v a
  parent : ∀ S v, fed E F S v → ¬seed E F S v → ∃ u, layer H F S u v
  single : ∀ u v w a b, H u v a → H w v b → F u v a = F w v b → u = w ∧ a = b
  rises : ∀ u v a, H u v a → d (F u v a) u < d (F u v a) v
  away : ∀ u v a, H u v a → ¬seed E F (F u v a) v

theorem choose_parents (E : Network V A) (F : Colors V A) :
    ∃ H d, Choice E H F d := by
  classical
  choose d hd using fun S : Set V => rooted_rank (layer E F S) (seed E F S)
  let needs (S : Set V) (v : V) := fed E F S v ∧ ¬seed E F S v
  have get (S : Set V) (v : V) (h : needs S v) :
      ∃ p : V × A, E p.1 v p.2 ∧ F p.1 v p.2 = S ∧ d S p.1 < d S v := by
    obtain ⟨u,⟨a,e,eq⟩,lt⟩ := (hd S v h.1).resolve_left h.2
    exact ⟨(u,a),e,eq,lt⟩
  choose p hp using get
  let H : Network V A := fun u v a => ∃ h : needs (F u v a) v, p (F u v a) v h = (u,a)
  refine ⟨H,d,?_⟩
  constructor
  · rintro u v a ⟨h,eq⟩
    have e := (hp _ _ h).1
    rw [eq] at e
    exact e
  · intro S v reach no
    let h : needs S v := ⟨reach,no⟩
    obtain ⟨u,a,eq⟩ : ∃ u a, p S v h = (u,a) := ⟨_,_,rfl⟩
    have same := (hp _ _ h).2.1
    rw [eq] at same
    change F u v a = S at same
    refine ⟨u,a,?_,same⟩
    unfold H
    rw [same]
    exact ⟨h,eq⟩
  · rintro u v w a b ⟨h,e⟩ ⟨k,f⟩ same
    have ep : (u,a) = (w,b) := by
      rw [← e, ← f]
      congr 1
    exact Prod.mk.inj ep
  · rintro u v a ⟨h,eq⟩
    have lt := (hp _ _ h).2.2
    rw [eq] at lt
    exact lt
  · rintro u v a ⟨h,_⟩
    exact h.2

end Calls
end Gossip

#print axioms Gossip.Calls.fed
#print axioms Gossip.Calls.Choice
#print axioms Gossip.Calls.choose_parents
