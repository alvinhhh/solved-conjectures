import GossipCuts

/-! Every terminal count from three onwards admits a counterexample. -/
namespace Gossip
open Node

private theorem two_indices (k : ℕ) (hk : 3 ≤ k) (i : Fin k)
    (h : ∀ j : Fin k, j = i) : False := by
  have e := (h ⟨0,by omega⟩).trans (h ⟨1,by omega⟩).symm
  exact Nat.zero_ne_one (congrArg Fin.val e)

theorem no_pivot (k : ℕ) (hk : 3 ≤ k) : ¬Pivot graph (terminals k) := by
  rintro ⟨r,I,O,h⟩
  cases r with
  | terminal i => exact two_indices k hk i (blocked h (.inl rfl))
  | gate i => exact two_indices k hk i (blocked h (.inr rfl))
  | entry p =>
    obtain ⟨i,hi⟩ := outside hk p
    exact hi (off_pair h p (.inl rfl) i)
  | exit p =>
    obtain ⟨i,hi⟩ := outside hk p
    exact hi (off_pair h p (.inr rfl) i)

/-- A finite oriented graph with k distinct designated terminals.
All ordered terminal pairs are connected by simple temporal paths.
Even an unrestricted root with arbitrary disjoint arc sets fails. -/
theorem terminal_counterexample (k : ℕ) (hk : 3 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (E : Arcs V) (L : Labels V) (t : Fin k → V),
      Function.Injective t ∧ (∀ a b, E a b → ¬E b a) ∧
      Connects E L (Set.range t) ∧ ¬Pivot E (Set.range t) := by
  exact ⟨Node k, inferInstance, graph, time, terminal, fun _ _ h => terminal.inj h,
    oriented, connects k, no_pivot k hk⟩

end Gossip

#print axioms Gossip.no_pivot
#print axioms Gossip.terminal_counterexample
