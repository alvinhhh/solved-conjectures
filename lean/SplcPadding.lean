import SplcNeighbors
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum

/-! Attach one private pair at each sink. Uniform indexing keeps the unused
pairs as disjoint two-cycles, including a spare pair for the empty game. -/
noncomputable section
namespace ThresholdMarket.Game

abbrev Node (V : Type) := V ⊕ Option V ⊕ Option V

variable {V : Type} [DecidableEq V] (g : Game V)

def padIn : Node V → Finset (Node V)
  | .inl v => (g.incoming v).image Sum.inl
  | .inr (.inl none) => {.inr (.inr none)}
  | .inr (.inl (some v)) =>
    if g.outgoing v = ∅ then {.inr (.inr (some v)), .inl v}
    else {.inr (.inr (some v))}
  | .inr (.inr w) => {.inr (.inl w)}

def padOut : Node V → Finset (Node V)
  | .inl v => if g.outgoing v = ∅ then {.inr (.inl (some v))}
    else (g.outgoing v).image Sum.inl
  | .inr (.inl w) => {.inr (.inr w)}
  | .inr (.inr w) => {.inr (.inl w)}

theorem pad_consistent (u v : Node V) : u ∈ g.padIn v ↔ v ∈ g.padOut u := by
  rcases u with i | a | b <;> rcases v with j | (_ | j) | w
  all_goals simp only [padIn, padOut]
  all_goals try split_ifs
  all_goals simp_all [g.consistent]
  all_goals first | exact eq_comm | (rintro rfl; contradiction)

def padded : Game (Node V) where
  incoming := g.padIn
  outgoing := g.padOut
  consistent := g.pad_consistent
  indegree v := by
    rcases v with i | (_ | j) | w
    · exact Finset.card_image_le.trans (g.indegree i)
    · simp [padIn]
    · simp only [padIn]; split <;> simp
    · simp [padIn]
  outdegree v := by
    rcases v with i | a | b
    · simp only [padOut]
      split
      · simp
      · exact Finset.card_image_le.trans (g.outdegree i)
    · simp [padOut]
    · simp [padOut]

theorem pad_live (u : Node V) : (g.padded.outgoing u).Nonempty := by
  change (g.padOut u).Nonempty
  rcases u with i | a | b
  · simp only [padOut]
    split
    · exact Finset.singleton_nonempty _
    · exact (Finset.nonempty_iff_ne_empty.mpr (by assumption)).image _
  · exact Finset.singleton_nonempty _
  · exact Finset.singleton_nonempty _

theorem restrict {y : Node V → ℝ} (hy : g.padded.Solves y) :
    g.Solves (fun v => y (.inl v)) := by
  intro v
  have h := hy (.inl v)
  change (0 ≤ y (.inl v) ∧ y (.inl v) ≤ 1) ∧
    ((∑ u ∈ (g.incoming v).image Sum.inl, y u) < 2 / 5 → 9 / 10 ≤ y (.inl v)) ∧
    (3 / 5 < (∑ u ∈ (g.incoming v).image Sum.inl, y u) → y (.inl v) ≤ 1 / 10) at h
  rw [Finset.sum_image (fun _ _ _ _ he => Sum.inl.inj he)] at h
  exact h

variable [Fintype V]

omit [DecidableEq V] in
theorem node_count : Fintype.card (Node V) = 3 * Fintype.card V + 2 := by
  simp [Node, Fintype.card_sum, Fintype.card_option]
  omega

abbrev Arc := g.padded.Edge

def network : Graph (Node V) g.Arc :=
  g.padded.graph ⟨.inr (.inl none), .inr (.inr none), by simp⟩

theorem network_live (v : Node V) : ∃ e, g.network.tail e = v := by
  obtain ⟨w,hw⟩ := g.pad_live v
  obtain ⟨a,ha,_⟩ := (g.padded.edge_iff v w).mpr ((g.padded.consistent v w).mpr hw)
  exact ⟨a,ha⟩

theorem pullback {y : Node V → ℝ} (hy : Threshold g.network y) :
    g.Solves (fun i => y (.inl i)) :=
  g.restrict ((g.padded.threshold_iff _ _).mp hy)

end ThresholdMarket.Game
end

#print axioms ThresholdMarket.Game.Node
#print axioms ThresholdMarket.Game.padIn
#print axioms ThresholdMarket.Game.padOut
#print axioms ThresholdMarket.Game.pad_consistent
#print axioms ThresholdMarket.Game.padded
#print axioms ThresholdMarket.Game.pad_live
#print axioms ThresholdMarket.Game.restrict
#print axioms ThresholdMarket.Game.node_count
#print axioms ThresholdMarket.Game.Arc
#print axioms ThresholdMarket.Game.network
#print axioms ThresholdMarket.Game.network_live
#print axioms ThresholdMarket.Game.pullback
