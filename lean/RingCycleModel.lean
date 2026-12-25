import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Lattice.Nat

/-! Total isolation of cycles of a fixed length in a simple graph. -/
namespace RingCycle
variable {V : Type*} (G : SimpleGraph V)

/-- The vertices of A carry a cycle of length m, not necessarily induced: m distinct
vertices of A, each adjacent to the next, and the last adjacent to the first. -/
def ContainsCycle (A : Set V) (m : ℕ) : Prop :=
  ∃ c : Fin m → V, Function.Injective c ∧ (∀ i, c i ∈ A) ∧
    ∀ i j : Fin m, j.val = (i.val + 1) % m → G.Adj (c i) (c j)

/-- The union of the closed neighborhoods of the vertices of D. -/
def closedNeighborhood (D : Finset V) : Set V :=
  {v | ∃ d ∈ D, v = d ∨ G.Adj d v}

/-- The subgraph induced by D has no isolated vertex. -/
def Total (D : Finset V) : Prop :=
  ∀ v ∈ D, ∃ w ∈ D, G.Adj v w

/-- D induces no isolated vertex, and deleting its closed neighborhood destroys
every cycle of length m. -/
def TotalIsolating (m : ℕ) (D : Finset V) : Prop :=
  Total G D ∧ ¬ ContainsCycle G (closedNeighborhood G D)ᶜ m

/-- The least order of a total m-cycle isolating set. -/
noncomputable def isolationNumber (m : ℕ) : ℕ :=
  sInf {k | ∃ D : Finset V, TotalIsolating G m D ∧ D.card = k}

/-- Connected graphs of order m+1 containing a cycle of length m. -/
def CyclePlus [Fintype V] (m : ℕ) : Prop :=
  G.Connected ∧ Fintype.card V = m + 1 ∧ ContainsCycle G Set.univ m

end RingCycle

#print axioms RingCycle.ContainsCycle
#print axioms RingCycle.closedNeighborhood
#print axioms RingCycle.Total
#print axioms RingCycle.TotalIsolating
#print axioms RingCycle.isolationNumber
#print axioms RingCycle.CyclePlus
