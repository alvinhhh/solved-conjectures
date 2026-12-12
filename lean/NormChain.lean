import NormBasic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.GCD.BigOperators

/-! Compound sequences. Index 0 denotes the first generator. -/
namespace InfinityGap
open Finset

def Compound (a b : ℕ → ℕ) (m : ℕ) : Prop :=
  (∀ i < m, 1 < a i ∧ a i < b i) ∧
  ∀ i < m, ∀ j ≤ i, Nat.Coprime (a i) (b j)

/-- Replace the first i entries in the product of the a's by b's. -/
def node (a b : ℕ → ℕ) (m i : ℕ) : ℕ :=
  (∏ j ∈ range i, b j) * ∏ j ∈ Ico i m, a j

def tail (a b : ℕ → ℕ) (m : ℕ) (i : Fin m) : ℕ := node a b m (i.val+1)

end InfinityGap
