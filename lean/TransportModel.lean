import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! Finite transport in units of a target's mass. -/
noncomputable section
namespace Transport
variable {A B : Type} [Fintype A] [Fintype B]

def Margins (p : A → B → ℝ) : Prop :=
  (∀ i j, 0 ≤ p i j) ∧
  (∀ i, ∑ j, p i j = (Fintype.card B : ℝ) / (Fintype.card A : ℝ)) ∧
  (∀ j, ∑ i, p i j = 1)

def value (c p : A → B → ℝ) : ℝ := ∑ i, ∑ j, c i j * p i j

def Optimal (c p : A → B → ℝ) : Prop :=
  Margins p ∧ ∀ q, Margins q → value c p ≤ value c q

def Rectangles (c : A → B → ℝ) : Prop :=
  ∀ i i' j j', i ≠ i' → j ≠ j' → c i j + c i' j' ≠ c i j' + c i' j

def Free (p : A → B → ℝ) : Prop :=
  ∀ i i' j j', i ≠ i' → j ≠ j' →
    0 < p i j → 0 < p i' j' → 0 < p i j' → 0 < p i' j → False

def degree (p : A → B → ℝ) (i : A) : ℕ := (Finset.univ.filter (fun j => 0 < p i j)).card
end Transport
