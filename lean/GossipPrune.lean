import GossipParents
import Mathlib.Data.Set.Card

/-! Pruning a color layer does not lose the inputs of a larger color. -/
namespace Gossip
namespace Calls
open Relation

variable {V A : Type} {E H : Network V A} {R : Arcs V} {F : Colors V A}
    {d : Set V → V → ℕ}

private theorem fed_in (c : Certificate E R F) {u v a} (h : E u v a) :
    fed E F (F u v a) v := by
  obtain ⟨z,hz,p⟩ := c.rooted _ _ _ h
  exact ⟨z,hz,.tail p ⟨a,h,rfl⟩⟩

private theorem Choice.keep [Fintype V] (p : Choice E H F d) (c : Certificate E R F)
    (n : ℕ) : ∀ (S : Set V) (v i : V), S.ncard = n → fed E F S v → i ∈ S →
      i = v ∨ ∃ u a, H u v a ∧ i ∈ F u v a ∧ F u v a ⊆ S := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro S v i rfl hv hi
    by_cases h : seed E F S v
    · rcases h i hi with e | ⟨u,a,e,m,sub⟩
      · exact Or.inl e
      rcases ih _ (Set.ncard_lt_ncard sub) _ v i rfl (fed_in c e) m with e' | ⟨w,b,f,r,t⟩
      · exact Or.inl e'
      · exact Or.inr ⟨w,b,f,r,t.trans sub.1⟩
    · obtain ⟨u,a,e,rfl⟩ := p.parent S v hv h
      exact Or.inr ⟨u,a,e,hi,Set.Subset.rfl⟩

theorem Choice.keep_seed [Fintype V] (p : Choice E H F d) (c : Certificate E R F)
    {S : Set V} {v : V} (h : seed E F S v) : seed H F S v := by
  intro i hi
  rcases h i hi with e | ⟨u,a,e,m,sub⟩
  · exact Or.inl e
  rcases p.keep c _ _ v i rfl (fed_in c e) m with e' | ⟨w,b,f,r,t⟩
  · exact Or.inl e'
  · exact Or.inr ⟨w,b,f,r,t.trans sub.1,fun bad => sub.2 (bad.trans t)⟩

private theorem Choice.route [Fintype V] (p : Choice E H F d) (c : Certificate E R F)
    (S : Set V) (n : ℕ) : ∀ v, d S v = n → fed E F S v → fed H F S v := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro v rfl hv
    by_cases h : seed E F S v
    · exact ⟨v,p.keep_seed c h,.refl⟩
    obtain ⟨u,a,e,rfl⟩ := p.parent S v hv h
    obtain ⟨z,hz,r⟩ := ih _ (p.rises _ _ _ e) u rfl (c.rooted _ _ _ (p.sub _ _ _ e))
    exact ⟨z,hz,.tail r ⟨a,e,rfl⟩⟩

theorem Choice.certificate [Fintype V] (p : Choice E H F d) (c : Certificate E R F) :
    Certificate H R F := by
  constructor
  · intro i z r
    rcases c.delivered _ _ r with e | ⟨u,a,e,m⟩
    · exact Or.inl e
    rcases p.keep c _ _ z i rfl (fed_in c e) m with e' | ⟨w,b,f,t,_⟩
    · exact Or.inl e'
    · exact Or.inr ⟨w,b,f,t⟩
  · intro u v a h
    exact p.route c _ _ u rfl (c.rooted _ _ _ (p.sub _ _ _ h))

end Calls
end Gossip

#print axioms Gossip.Calls.Choice.keep_seed
#print axioms Gossip.Calls.Choice.certificate
