import GossipForest
import GossipFamily
import GossipPivot
import GossipTwo

/-! Terminal gossip has a forest characterization, but a single
place to gather and broadcast the messages need not exist. -/
namespace Gossip

variable {V : Type}

def single (E : Arcs V) : Calls.Network V Unit := fun u v _ => E u v

private theorem lift_path {E : Arcs V} {L : Labels V} {s : List V} {n : ℕ} {x y : V}
    (h : Path E L s n x y) : Calls.Path (single E) (fun u v _ => L u v) s n x y := by
  induction h with
  | stop ha => exact .stop ha
  | step ha he lt _ ih => exact .step (a := ()) ha he lt ih

theorem single_pivot {E : Arcs V} {T : Set V} (h : Calls.Pivot (single E) T) : Pivot E T := by
  obtain ⟨r,I,O,h⟩ := h
  refine ⟨r,Calls.support I,Calls.support O,?_,?_,?_,h.gather,h.spread⟩
  · rintro u v ⟨a,e⟩
    exact h.inward _ _ _ e
  · rintro u v ⟨a,e⟩
    exact h.outward _ _ _ e
  · rintro u v ⟨⟨⟩,e⟩ ⟨⟨⟩,f⟩
    exact h.separate _ _ _ e f

namespace Calls

/-- Shifting all labels together puts the timetable in the positive integers. -/
theorem shift {A : Type} {E : Network V A} {L : Times V A}
    {s : List V} {n : ℕ} {x y : V} (p : Path E L s n x y) (m : ℕ) (b : m ≤ n+1) :
    Path E (fun i z a => L i z a + 1) s m x y := by
  induction p generalizing m with
  | stop h => exact .stop h
  | step fresh e bound _ ih =>
    exact .step fresh e (Nat.le_trans b (Nat.succ_le_succ bound)) (ih _ (Nat.le_refl _))

theorem positive_iff [Fintype V] {A : Type} [Fintype A] (E : Network V A) (R : Arcs V) :
    (∃ L : Times V A, (∀ i z a, 0 < L i z a) ∧ serves E L R) ↔ ∃ H F, Forests E R H F := by
  rw [← requests_iff]
  constructor
  · exact fun ⟨L,_,h⟩ => ⟨L,h⟩
  · rintro ⟨L,h⟩
    exact ⟨fun i z a => L i z a + 1,fun _ _ _ => Nat.succ_pos _,
      fun i z r => shift (h _ _ r) 0 (Nat.zero_le _)⟩

/-- The direct pivot criterion works for two terminals, allowing them to coincide. -/
theorem pair_iff [Fintype V] {A : Type} (E : Network V A) (a b : V) :
    (∃ L, Connects E L {a,b}) ↔ Pivot E {a,b} :=
  ⟨fun ⟨_,h⟩ => two_terminals h, pivot_suffices⟩

/-- Already in a finite oriented graph, a feasible request clique of any
size at least three can have no pivot, even among the nonterminals. -/
theorem terminal_failure (k : ℕ) (hk : 3 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (E : Network V Unit) (L : Times V Unit) (t : Fin k → V),
      Function.Injective t ∧ (∀ u v a b, E u v a → ¬E v u b) ∧
      Connects E L (Set.range t) ∧ ¬Pivot E (Set.range t) := by
  obtain ⟨V,hV,E,L,t,injt,ori,good,bad⟩ := terminal_counterexample k hk
  exact ⟨V,hV,single E,fun u v _ => L u v,t,injt,fun u v _ _ => ori u v,
    fun u hu v hv => lift_path (good u hu v hv),fun h => bad (single_pivot h)⟩

end Calls
end Gossip

#print axioms Gossip.single
#print axioms Gossip.single_pivot
#print axioms Gossip.Calls.shift
#print axioms Gossip.Calls.positive_iff
#print axioms Gossip.Calls.pair_iff
#print axioms Gossip.Calls.terminal_failure
