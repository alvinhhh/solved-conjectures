import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.SDiff

/-! Slow coloring on the uncolored vertex set S. -/
namespace Slow
open Finset
variable {V : Type*} (G : SimpleGraph V)

def Free (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y

/-- No independent set of three neighbors of one vertex. -/
def ClawFree : Prop :=
  ∀ (z : V) (A : Finset V), Free G A → (∀ x ∈ A, G.Adj z x) → A.card ≤ 2

def Proper (S : Finset V) (f : V → ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y

def Coloring (S : Finset V) (f : V → ℕ) : Prop :=
  Proper G S f ∧ ∀ x ∈ S, 0 < f x

noncomputable def chromatic (S : Finset V) : ℕ :=
  sInf {n | ∃ f : V → ℕ, Coloring G S f ∧ (∑ x ∈ S, f x) = n}

variable [DecidableEq V]

/-- Painter has a finite response tree keeping the total remaining cost at most b. -/
def Budget (S : Finset V) (b : ℕ) : Prop :=
  ∀ M : Finset V, M ⊆ S → M.Nonempty →
    ∃ (I : Finset V) (c : ℕ), I ⊆ M ∧ I.Nonempty ∧ Free G I ∧
      M.card + c ≤ b ∧ (∀ _ : (S \ I).card < S.card, Budget (S \ I) c)
termination_by S.card
decreasing_by assumption

noncomputable def cost (S : Finset V) : ℕ := sInf {b | Budget G S b}

end Slow

#print axioms Slow.Free
#print axioms Slow.ClawFree
#print axioms Slow.Proper
#print axioms Slow.Coloring
#print axioms Slow.chromatic
#print axioms Slow.Budget
#print axioms Slow.cost
