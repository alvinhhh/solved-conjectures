import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The marked voters have labels in α and integer weights w.
The other m voters are distinct and have weight one.
-/
namespace Packel
open Finset
variable {α : Type} [DecidableEq α]

def need (w : α → ℕ) (T : ℕ) (S : Finset α) : ℕ := T - ∑ i ∈ S, w i

/-- Reach the quota and lose after any single deletion. For a unit
voter, this is equivalent to exact equality at the quota. -/
def minimal (w : α → ℕ) (T : ℕ) (S : Finset α) (l : ℕ) : Prop :=
  T ≤ (∑ i ∈ S, w i) + l ∧ (l = 0 ∨ (∑ i ∈ S, w i) + l = T) ∧
    ∀ i ∈ S, (∑ j ∈ S.erase i, w j) + l < T

instance (w : α → ℕ) (T : ℕ) (S : Finset α) (l : ℕ) : Decidable (minimal w T S l) := by
  unfold minimal
  infer_instance

def valid (w : α → ℕ) (m T : ℕ) (S : Finset α) : Prop :=
  need w T S ≤ m ∧ minimal w T S (need w T S)

instance (w : α → ℕ) (m T : ℕ) (S : Finset α) : Decidable (valid w m T S) := by
  unfold valid
  infer_instance

def count (w : α → ℕ) (m T : ℕ) (S : Finset α) : ℚ :=
  if valid w m T S then (m.choose (need w T S) : ℚ) else 0

def mass (w : α → ℕ) (m T : ℕ) (S : Finset α) : ℚ :=
  count w m T S / ((S.card : ℚ) + need w T S)

def units (w : α → ℕ) (m T : ℕ) (S : Finset α) : ℚ :=
  (need w T S : ℚ) * mass w m T S

theorem mass_nonneg (w : α → ℕ) (m T : ℕ) (S : Finset α) :
    0 ≤ mass w m T S := by
  unfold mass count
  split <;> positivity

theorem units_nonneg (w : α → ℕ) (m T : ℕ) (S : Finset α) :
    0 ≤ units w m T S :=
  mul_nonneg (Nat.cast_nonneg _) (mass_nonneg _ _ _ _)

variable [Fintype α]

def markedTotal (w : α → ℕ) (m T : ℕ) : ℚ :=
  ∑ S ∈ (univ : Finset α).powerset, (S.card : ℚ) * mass w m T S

def unitTotal (w : α → ℕ) (m T : ℕ) : ℚ :=
  ∑ S ∈ (univ : Finset α).powerset, units w m T S

def groupsTotal (w : α → ℕ) (m T : ℕ) : ℚ :=
  ∑ S ∈ (univ : Finset α).powerset, count w m T S

end Packel
