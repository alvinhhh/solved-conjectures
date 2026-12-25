import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Fractional matching in arrival order. The row and column capacities
are the two vertex constraints in a bipartite incidence matrix. -/
namespace Arrivals
open Finset
open scoped Classical

abbrev Net (V : Type) := V → V → Prop
abbrev Weights (V : Type) := V → V → ℝ

variable {V : Type} [Fintype V]

def mass (x : Weights V) : ℝ := ∑ i, ∑ j, x i j

structure Legal (g : Net V) (x : Weights V) : Prop where
  pos : ∀ i j, 0 ≤ x i j
  supp : ∀ i j, ¬g i j → x i j = 0
  row : ∀ i, ∑ j, x i j ≤ 1
  col : ∀ j, ∑ i, x i j ≤ 1

def Binary {U : Type} (x : Weights U) : Prop :=
  ∀ i j, x i j = 0 ∨ x i j = 1

def Beats (g : Net V) (c : ℝ) (x : Weights V) : Prop :=
  Legal g x ∧ ∀ z, Legal g z → Binary z → c * mass z ≤ mass x

noncomputable def degree (g : Net V) (v : Bool × V) : ℕ :=
  if v.1 then ∑ i, (if g i v.2 then 1 else 0)
  else ∑ j, (if g v.2 j then 1 else 0)

/-- A single order of all vertices from both sides. -/
def Sorted {U : Type} (s d : U → ℕ) : Prop :=
  Function.Injective s ∧ ∀ u v, s u ≤ s v → d v ≤ d u

/-- The two visible bipartite subgraphs agree through time t. -/
def Visible {U : Type} (s : Bool × U → ℕ) (g h : Net U) (t : ℕ) : Prop :=
  ∀ i j, s (false,i) ≤ t → s (true,j) ≤ t → (g i j ↔ h i j)

/-- The algorithm may even know both sides, the full order and all final
degrees in advance. Only incidences with earlier vertices are revealed.
For the upper bound it suffices to test equal side sizes. -/
def Ordered (c : ℝ) : Prop :=
  ∀ (U : Type) [Fintype U] (s d : Bool × U → ℕ), Sorted s d →
    ∃ A : Net U → Weights U,
      (∀ g, degree g = d → Beats g c (A g)) ∧
      ∀ g h, degree g = d → degree h = d → ∀ t, Visible s g h t →
        ∀ i j, s (false,i) ≤ t → s (true,j) ≤ t → A g i j = A h i j

def Same {n : ℕ} (g h : Net (Fin n)) (t : ℕ) : Prop :=
  ∀ i j, i.val ≤ t → j.val ≤ t → (g i j ↔ h i j)

/-- A solver on n ordinary arrivals, ignorant of the two sides. -/
def FiniteRule (n : ℕ) (c loss : ℝ) : Prop :=
  ∃ A : Net (Fin n) → Weights (Fin n),
    (∀ g, (∀ i j, g i j ↔ g j i) →
       Legal g (A g) ∧ (∀ i j, A g i j = A g j i) ∧
       ∀ z, Legal g z → Binary z → c * mass z ≤ mass (A g) + loss) ∧
    ∀ g h, (∀ i j, g i j ↔ g j i) → (∀ i j, h i j ↔ h j i) →
      ∀ t, Same g h t → ∀ i j, i.val ≤ t → j.val ≤ t → A g i j = A h i j

end Arrivals

#print axioms Arrivals.Net
#print axioms Arrivals.Weights
#print axioms Arrivals.mass
#print axioms Arrivals.Legal
#print axioms Arrivals.Binary
#print axioms Arrivals.Beats
#print axioms Arrivals.degree
#print axioms Arrivals.Sorted
#print axioms Arrivals.Visible
#print axioms Arrivals.Ordered
#print axioms Arrivals.Same
#print axioms Arrivals.FiniteRule
