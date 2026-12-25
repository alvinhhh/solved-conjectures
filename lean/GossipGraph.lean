import GossipModel
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.DeriveFintype

/-! Every pair of terminals shares a single directed arc. Each terminal
also has its own unique incoming arc, one step further down the route. -/
namespace Gossip

abbrev Pair (k : ℕ) := {p : Fin k × Fin k // p.1 < p.2}

inductive Node (k : ℕ) where
  | terminal (i : Fin k)
  | entry (p : Pair k)
  | exit (p : Pair k)
  | gate (i : Fin k)
  deriving DecidableEq, Fintype

open Node
variable {k : ℕ}

def incident (i : Fin k) (p : Pair k) : Prop :=
  i = p.val.1 ∨ i = p.val.2

theorem between {i j : Fin k} (h : i ≠ j) :
    ∃ p : Pair k, incident i p ∧ incident j p := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨⟨(i,j),h⟩, Or.inl rfl, Or.inr rfl⟩
  · exact ⟨⟨(j,i),h⟩, Or.inr rfl, Or.inl rfl⟩

theorem other {i : Fin k} {p : Pair k} (h : incident i p) :
    ∃ j : Fin k, i ≠ j ∧ incident j p := by
  rcases h with rfl | rfl
  · exact ⟨_, p.property.ne, Or.inr rfl⟩
  · exact ⟨_, p.property.ne.symm, Or.inl rfl⟩

theorem unique_pair {i j : Fin k} (h : i ≠ j) {p q : Pair k}
    (a : incident i p) (b : incident j p) (c : incident i q) (d : incident j q) :
    p = q := by
  have hp := p.property
  have hq := q.property
  apply Subtype.ext
  apply Prod.ext <;> unfold incident at * <;> omega

theorem outside (hk : 3 ≤ k) (p : Pair k) :
    ∃ i : Fin k, ¬incident i p := by
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨1, by omega⟩
  let c : Fin k := ⟨2, by omega⟩
  by_cases ha : incident a p
  · by_cases hb : incident b p
    · refine ⟨c, ?_⟩
      simp only [incident, Fin.ext_iff, a, b, c] at ha hb ⊢
      omega
    · exact ⟨b,hb⟩
  · exact ⟨a,ha⟩

def graph : Arcs (Node k)
  | terminal i, entry p => incident i p
  | entry p, exit q => p = q
  | exit p, gate i => incident i p
  | gate i, terminal j => i = j
  | _, _ => False

def time : Labels (Node k)
  | terminal _, _ => 1
  | entry _, _ => 2
  | exit _, _ => 3
  | gate _, _ => 4

def terminals (k : ℕ) : Set (Node k) := Set.range terminal

theorem oriented (u v : Node k) (h : graph u v) : ¬graph v u := by
  cases u <;> cases v <;> simp only [graph] at * <;> trivial

theorem connects (k : ℕ) : Connects graph time (terminals k) := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  by_cases h : i = j
  · subst j
    exact .stop (by simp)
  obtain ⟨p,hi,hj⟩ := between h
  refine .step (b := entry p) (by simp) hi (by simp [time]) ?_
  refine .step (b := exit p) (by simp) (show p = p from rfl) (by simp [time]) ?_
  refine .step (b := gate j) (by simp) hj (by simp [time]) ?_
  refine .step (b := terminal j) (by simp) (show j = j from rfl) (by simp [time]) ?_
  exact .stop (by simp [Ne.symm h])

end Gossip

#print axioms Gossip.Pair
#print axioms Gossip.Node
#print axioms Gossip.incident
#print axioms Gossip.between
#print axioms Gossip.other
#print axioms Gossip.unique_pair
#print axioms Gossip.outside
#print axioms Gossip.graph
#print axioms Gossip.time
#print axioms Gossip.terminals
#print axioms Gossip.oriented
#print axioms Gossip.connects
