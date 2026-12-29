import FoldProfiles
import Mathlib.Combinatorics.Young.YoungDiagram

namespace FoldGap

/-- The largest square in the top left corner has side length d. -/
def IsDurfee (μ : YoungDiagram) (d : ℕ) : Prop :=
  (∀ i < d, (i,i) ∈ μ) ∧ (d,d) ∉ μ

def arms (μ : YoungDiagram) (d i : ℕ) : ℕ := if i < d then μ.rowLen i - d else 0
def legs (μ : YoungDiagram) (d i : ℕ) : ℕ := if i < d then μ.colLen i - d else 0

/-- Cells in a diagram with d-square, rightward arms and downward legs. -/
def zone (d : ℕ) (a b : ℕ → ℕ) (i j : ℕ) : Prop :=
  (i < d ∧ j < d + a i) ∨ (j < d ∧ i < d + b j)

end FoldGap
