import GossipColors
import GossipDistance
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Lattice.Fold

/-! Order calls first by color size and then by distance to a seed in
the single-color digraph. An earlier call always precedes each use. -/
namespace Gossip
namespace Calls

variable {V A : Type} {E : Network V A} {R : Arcs V} {F : Colors V A}

/-- A timetable that respects the two kinds of dependencies. -/
structure Schedule (E : Network V A) (F : Colors V A) (L : Times V A) : Prop where
  smaller : ∀ u v w a b, F u v a ⊂ F v w b → L u v a < L v w b
  relay : ∀ v w b, E v w b → seed E F (F v w b) v ∨
    ∃ u a, E u v a ∧ F u v a = F v w b ∧ L u v a < L v w b

theorem schedule [Fintype V] [Fintype A] (h : Certificate E R F) : ∃ L, Schedule E F L := by
  classical
  choose d hd using fun S : Set V => rooted_rank (layer E F S) (seed E F S)
  let level (a : V × V × A) := d (F a.1 a.2.1 a.2.2) a.1
  let B := Finset.univ.sup level + 1
  have bd (u v : V) (a : A) : d (F u v a) u < B :=
    Nat.lt_succ_of_le (Finset.le_sup (f := level) (Finset.mem_univ (u,v,a)))
  let L : Times V A := fun u v a => (F u v a).ncard * B + d (F u v a) u
  refine ⟨L, ⟨?_, ?_⟩⟩
  · intro u v w a b lt
    calc
      L u v a < (F u v a).ncard * B + B := Nat.add_lt_add_left (bd u v a) _
      _ = ((F u v a).ncard + 1) * B := (Nat.succ_mul _ _).symm
      _ ≤ (F v w b).ncard * B := Nat.mul_le_mul_right B (Set.ncard_lt_ncard lt)
      _ ≤ L v w b := Nat.le_add_right _ _
  · intro v w b e
    rcases hd _ v (h.rooted v w b e) with hs | ⟨u,⟨a,hu,he⟩,hl⟩
    · exact Or.inl hs
    · refine Or.inr ⟨u,a,hu,he,?_⟩
      simp only [L, he]
      exact Nat.add_lt_add_left hl _

private theorem ready {L : Times V A} (h : Schedule E F L) (n : ℕ) :
    ∀ v w b, L v w b = n → E v w b → ∀ i ∈ F v w b, Knows E L i v n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro v w b rfl vw i mem
    rcases h.relay _ _ _ vw with build | ⟨u,a,uv,same,lt⟩
    · rcases build i mem with rfl | ⟨u,a,uv,hi,sub⟩
      · exact .initial _
      · have lt := h.smaller _ _ _ _ _ sub
        exact .accept uv lt (ih _ lt u v a rfl uv i hi)
    · exact .accept uv lt (ih _ lt u v a rfl uv i (same.symm ▸ mem))

theorem realize [Fintype V] [Fintype A] (h : Certificate E R F) :
    ∃ L : Times V A, ∀ i z, R i z → ∃ n, Knows E L i z n := by
  obtain ⟨L,good⟩ := schedule h
  refine ⟨L, ?_⟩
  intro i z r
  rcases h.delivered _ _ r with rfl | ⟨u,a,e,hi⟩
  · exact ⟨0,.initial 0⟩
  · exact ⟨L u z a+1,.accept e (Nat.lt_succ_self _) (ready good _ u z a rfl e i hi)⟩

end Calls
end Gossip

#print axioms Gossip.Calls.Schedule
#print axioms Gossip.Calls.schedule
#print axioms Gossip.Calls.realize
