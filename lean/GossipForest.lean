import GossipSchedule
import GossipPrune
import GossipPaths

/-! Static out-forests for an arbitrary set of directed requests. -/
namespace Gossip
namespace Calls

variable {V A : Type} {E H : Network V A} {L : Times V A} {R : Arcs V}

def serves (E : Network V A) (L : Times V A) (R : Arcs V) : Prop :=
  ∀ i z, R i z → Path E L [] 0 i z

/-- A packing of disjoint directed out-forests indexed by nonempty
sets of requested sources. In a layer each vertex has at most one parent,
depth strictly increases, and every transmitting vertex is fed by a root
where the color can be assembled from the local message and strictly smaller layers. -/
structure Forests (E : Network V A) (R : Arcs V) (H : Network V A) (F : Colors V A) : Prop where
  sub : ∀ u v a, H u v a → E u v a
  used : ∀ u v a, H u v a → (F u v a).Nonempty ∧ F u v a ⊆ sources R
  chain : Nested F
  one : ∀ u v w a b, H u v a → H w v b → F u v a = F w v b → u = w ∧ a = b
  rising : ∃ d : Set V → V → ℕ, ∀ u v a, H u v a → d (F u v a) u < d (F u v a) v
  roots : ∀ u v a, H u v a → ¬seed H F (F u v a) v
  covers : Certificate H R F

theorem pack [Fintype V] (h : serves E L R) :
    ∃ H F, Forests E R H F := by
  have c := extract (E := E) (R := R) L (fun i z h' => paths_iff.mp (h i z h'))
  obtain ⟨H,d,p⟩ := choose_parents E (payload R E L)
  refine ⟨H,_,p.sub,?_,payload_nested _ _ _,p.single,⟨d,p.rises⟩,?_,p.certificate c⟩
  · intro u v a e
    refine ⟨?_,payload_sources _ _ _ u v a⟩
    by_contra empty
    exact p.away u v a e (fun i m => (empty ⟨i,m⟩).elim)
  · intro u v a e hs
    apply p.away u v a e
    intro i m
    rcases hs i m with r | ⟨w,b,wb,t⟩
    · exact Or.inl r
    · exact Or.inr ⟨w,b,p.sub _ _ _ wb,t⟩

private theorem on_more (sub : ∀ u v a, H u v a → E u v a)
    {i z : V} {n : ℕ} (h : Knows H L i z n) : Knows E L i z n := by
  induction h with
  | initial => exact .initial _
  | accept e lt _ ih => exact .accept (sub _ _ _ e) lt ih

theorem requests_iff [Fintype V] [Fintype A] (E : Network V A) (R : Arcs V) :
    (∃ L, serves E L R) ↔ ∃ H F, Forests E R H F := by
  constructor
  · rintro ⟨_,h⟩
    exact pack h
  · rintro ⟨H,F,f⟩
    obtain ⟨L,h⟩ := realize f.covers
    refine ⟨L,?_⟩
    intro i z r
    obtain ⟨n,k⟩ := h _ _ r
    exact paths_iff.mpr ⟨n,on_more f.sub k⟩

theorem terminals_iff [Fintype V] [Fintype A] (E : Network V A) (T : Set V) :
    (∃ L, Connects E L T) ↔ ∃ H F, Forests E (fun i j => i ∈ T ∧ j ∈ T) H F := by
  rw [← requests_iff]
  exact ⟨fun ⟨L,h⟩ => ⟨L,fun i z r => h i r.1 z r.2⟩,
    fun ⟨L,h⟩ => ⟨L,fun i hi z hz => h i z ⟨hi,hz⟩⟩⟩

end Calls
end Gossip

#print axioms Gossip.Calls.serves
#print axioms Gossip.Calls.Forests
#print axioms Gossip.Calls.pack
#print axioms Gossip.Calls.requests_iff
#print axioms Gossip.Calls.terminals_iff
