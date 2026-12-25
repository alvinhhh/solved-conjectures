import RingCycleGraph
import RingCycleAudit
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum

/-! A negative answer to the proposed bound on total cycle isolation. -/
namespace RingCycle
open SimpleGraph

/-- The proposed bound for every cycle length m at least four and every connected finite
simple graph other than a cycle of length m and the graphs of order m+1 containing one. -/
def ProposedBound : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    ¬ Nonempty (G ≃g cycleGraph m) → ¬ CyclePlus G m →
      (isolationNumber G m : ℚ) ≤ 2 * (Fintype.card V : ℚ) / ((m : ℚ) + 2)

/-- The full proposed statement, for a given family of further equality graphs. -/
def ProposedStatement
    (Corona : ∀ (_ : ℕ) (V : Type) [Fintype V], SimpleGraph V → Prop) : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    ¬ Nonempty (G ≃g cycleGraph m) → ¬ CyclePlus G m →
      (isolationNumber G m : ℚ) ≤ 2 * (Fintype.card V : ℚ) / ((m : ℚ) + 2) ∧
      ((isolationNumber G m : ℚ) = 2 * (Fintype.card V : ℚ) / ((m : ℚ) + 2) ↔
        (Fintype.card V = m + 2 ∧ ContainsCycle G Set.univ m) ∨ Corona m V G)

theorem ring_not_cycle : ¬ Nonempty (ring ≃g cycleGraph 6) := by
  rintro ⟨e⟩
  have h := Fintype.card_congr e.toEquiv
  simp only [Fintype.card_fin] at h
  omega

theorem ring_not_plus : ¬ CyclePlus ring 6 := by
  rintro ⟨_, h, _⟩
  simp only [Fintype.card_fin] at h
  omega

theorem ring_exceeds :
    2 * (Fintype.card (Fin 15) : ℚ) / (((6 : ℕ) : ℚ) + 2) < (isolationNumber ring 6 : ℚ) := by
  rw [ring_isolation, Fintype.card_fin]
  norm_num

/-- One connected graph of order fifteen, outside both exceptional classes, exceeds the bound. -/
theorem counterexample : ring.Connected ∧ ¬ Nonempty (ring ≃g cycleGraph 6) ∧
    ¬ CyclePlus ring 6 ∧ isolationNumber ring 6 = 4 ∧
      2 * (Fintype.card (Fin 15) : ℚ) / (((6 : ℕ) : ℚ) + 2) < (isolationNumber ring 6 : ℚ) :=
  ⟨ring_connected, ring_not_cycle, ring_not_plus, ring_isolation, ring_exceeds⟩

theorem proposed_bound_false : ¬ ProposedBound := fun h =>
  absurd (h 6 (by omega) (Fin 15) ring ring_connected ring_not_cycle ring_not_plus)
    (not_le.mpr ring_exceeds)

/-- The full statement fails for every reading of the corona family. -/
theorem proposed_statement_false
    (Corona : ∀ (_ : ℕ) (V : Type) [Fintype V], SimpleGraph V → Prop) :
    ¬ ProposedStatement Corona := fun h =>
  proposed_bound_false fun m hm V _ G h1 h2 h3 => (h m hm V G h1 h2 h3).1

end RingCycle

#print axioms RingCycle.ProposedBound
#print axioms RingCycle.ProposedStatement
#print axioms RingCycle.ring_not_cycle
#print axioms RingCycle.ring_not_plus
#print axioms RingCycle.ring_exceeds
#print axioms RingCycle.counterexample
#print axioms RingCycle.proposed_bound_false
#print axioms RingCycle.proposed_statement_false
