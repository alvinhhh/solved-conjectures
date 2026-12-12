import SplcBids
import Mathlib.Data.Fintype.Sigma

/-! From a game on neighbor sets to the edge-indexed model.
There is exactly one edge per ordered adjacent pair. -/
noncomputable section
namespace ThresholdMarket

structure Game (V : Type) where
  incoming : V → Finset V
  outgoing : V → Finset V
  consistent : ∀ u v, u ∈ incoming v ↔ v ∈ outgoing u
  indegree : ∀ v, (incoming v).card ≤ 2
  outdegree : ∀ u, (outgoing u).card ≤ 2

namespace Game

variable {V : Type} (g : Game V)

def Solves (y : V → ℝ) : Prop :=
  ∀ v, (0 ≤ y v ∧ y v ≤ 1) ∧
    ((∑ u ∈ g.incoming v, y u) < 2 / 5 → 9 / 10 ≤ y v) ∧
    (3 / 5 < (∑ u ∈ g.incoming v, y u) → y v ≤ 1 / 10)

abbrev Edge := (v : V) × ↥(g.incoming v)

def src (e : g.Edge) := e.2.val

def dst (e : g.Edge) := e.1

theorem edge_ext {a b : g.Edge} (hs : g.src a = g.src b) (ht : g.dst a = g.dst b) :
    a = b := by
  rcases a with ⟨v, a, ha⟩
  rcases b with ⟨w, b, hb⟩
  change v = w at ht
  change a = b at hs
  subst w
  subst b
  rfl

theorem edge_iff (u v : V) : (∃ e, g.src e = u ∧ g.dst e = v) ↔ u ∈ g.incoming v := by
  constructor
  · rintro ⟨⟨w,z,h⟩,rfl,rfl⟩
    exact h
  · exact fun h => ⟨⟨v,u,h⟩,rfl,rfl⟩

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem size : Fintype.card g.Edge ≤ 2 * Fintype.card V := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : V, 2 := Finset.sum_le_sum (fun v _ => by
      rw [Fintype.card_coe]; exact g.indegree v)
    _ = _ := by simp [mul_comm]

theorem incoming_size (v : V) : (enter g.dst v).card ≤ 2 := by
  apply le_trans _ (g.indegree v)
  apply Finset.card_le_card_of_injOn g.src
  · intro a ha
    exact (g.edge_iff _ _).mp ⟨a,rfl,(Finset.mem_filter.mp ha).2⟩
  · intro a ha b hb he
    exact g.edge_ext he ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)

theorem outgoing_size (u : V) : (enter g.src u).card ≤ 2 := by
  apply le_trans _ (g.outdegree u)
  apply Finset.card_le_card_of_injOn g.dst
  · intro a ha
    exact (g.consistent _ _).mp ((g.edge_iff _ _).mp ⟨a,(Finset.mem_filter.mp ha).2,rfl⟩)
  · intro a ha b hb he
    exact g.edge_ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) he

def graph (h : ∃ v w : V, v ≠ w) : Graph V g.Edge :=
  ⟨g.src,g.dst,g.outgoing_size,g.incoming_size,h⟩

theorem incoming_sum (y : V → ℝ) (v : V) :
    (∑ e ∈ enter g.dst v, y (g.src e)) = ∑ u ∈ g.incoming v, y u := by
  refine Finset.sum_bij (fun a _ => g.src a) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    exact (g.edge_iff _ _).mp ⟨a,rfl,(Finset.mem_filter.mp ha).2⟩
  · intro a ha b hb he
    exact g.edge_ext he ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  · intro u hu
    exact ⟨⟨v,u,hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩

theorem threshold_iff (h : ∃ v w : V, v ≠ w) (y : V → ℝ) :
    Threshold (g.graph h) y ↔ g.Solves y := by
  simp only [Threshold, Solves, graph, g.incoming_sum]

end Game
end ThresholdMarket
end

#print axioms ThresholdMarket.Game
#print axioms ThresholdMarket.Game.Solves
#print axioms ThresholdMarket.Game.Edge
#print axioms ThresholdMarket.Game.src
#print axioms ThresholdMarket.Game.dst
#print axioms ThresholdMarket.Game.edge_ext
#print axioms ThresholdMarket.Game.edge_iff
#print axioms ThresholdMarket.Game.size
#print axioms ThresholdMarket.Game.incoming_size
#print axioms ThresholdMarket.Game.outgoing_size
#print axioms ThresholdMarket.Game.graph
#print axioms ThresholdMarket.Game.incoming_sum
#print axioms ThresholdMarket.Game.threshold_iff
