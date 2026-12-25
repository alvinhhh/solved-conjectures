import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A twelve-good instance for the three-agent pairwise intersection question.
A partition or allocation labels every good by its recipient. -/
namespace PairShares

abbrev Item := Fin 12
abbrev Person := Fin 3
abbrev Partition := Item → Person
abbrev Row := Item → ℕ
abbrev Market := Person → Row

def inBundle (i j : Person) : ℕ := if i = j then 1 else 0

def value (u : Row) (p : Partition) (r : Person) : ℕ :=
  ∑ g, u g * inBundle (p g) r

/-- The partition guarantees t, and no partition guarantees more. -/
def Maximin (u : Row) (p : Partition) (t : ℕ) : Prop :=
  (∀ r, t ≤ value u p r) ∧ ∀ q : Partition, ∃ r, value u q r ≤ t

/-- An allocation does not split any of the intersections. -/
def Whole (p q x : Partition) : Prop :=
  ∀ g h, p g = p h → q g = q h → x g = x h

def Preserves (s : Person → Partition) (x : Partition) : Prop :=
  ∃ i j, i ≠ j ∧ Whole (s i) (s j) x

def twelve {α : Type} (a b c d e f g h i j k l : α) (m : Item) : α :=
  match m.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f
  | 6 => g | 7 => h | 8 => i | 9 => j | 10 => k | _ => l

def three {α : Type} (a b c : α) (m : Person) : α :=
  match m.val with
  | 0 => a | 1 => b | _ => c

def base : Market := three
  (twelve 0 20 11 18 1 9 3 9 5 1 15 1)
  (twelve 1 21 11 18 1 8 3 8 4 1 17 0)
  (twelve 1 21 11 18 1 8 3 8 6 0 15 1)

def intended : Person → Partition := three
  (twelve 0 0 0 1 1 1 1 2 2 2 2 2)
  (twelve 1 1 2 0 0 1 2 0 0 1 2 2)
  (twelve 1 2 1 1 2 0 2 0 2 2 0 1)

theorem three_cases (p : Person) : p = 0 ∨ p = 1 ∨ p = 2 := (by decide : ∀ q : Fin 3, q = 0 ∨ q = 1 ∨ q = 2) p

theorem sum_items (f : Item → ℕ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 +
      f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, ← add_assoc]
  rfl

end PairShares

#print axioms PairShares.Item
#print axioms PairShares.Person
#print axioms PairShares.Partition
#print axioms PairShares.Row
#print axioms PairShares.Market
#print axioms PairShares.inBundle
#print axioms PairShares.value
#print axioms PairShares.Maximin
#print axioms PairShares.Whole
#print axioms PairShares.Preserves
#print axioms PairShares.twelve
#print axioms PairShares.three
#print axioms PairShares.base
#print axioms PairShares.intended
#print axioms PairShares.three_cases
#print axioms PairShares.sum_items
