import Mathlib.Algebra.Order.Group.Defs

namespace HeapBudget

/-- Sizes of heaps fuzzy with zero in the finite range. -/
def fuzzySize (h : ℕ) : Prop :=
  h = 1 ∨ h = 2 ∨ h = 4 ∨ h = 5 ∨ h = 7 ∨ h = 8 ∨ h = 10 ∨ h = 13 ∨ h = 14 ∨
  h = 16 ∨ h = 19 ∨ h = 20 ∨ h = 22 ∨ h = 25 ∨ h = 26 ∨ h = 28 ∨ h = 34 ∨ h = 40 ∨ h = 46

/-- The sizes requiring a direct comparison with ↑. -/
def comparisonSize (h : ℕ) : Prop :=
  h = 11 ∨ h = 17 ∨ h = 23 ∨ h = 29 ∨ h = 32 ∨ h = 38 ∨ h = 44 ∨ h = 50

variable {G : Type*} [AddCommGroup G] [PartialOrder G]

/-- Order laws for the legal moves, the uniform bound, and finite game evaluations. -/
structure HeapFacts (A : ℕ → G) (up : G) : Prop where
  rightNonneg : ∀ {h : ℕ}, 3 ≤ h → (¬ A (h - 2) ≤ 0) →
    (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i + j = h - 2 → ¬ A i + A j ≤ 0) → 0 ≤ A h
  leftSplit : ∀ {h i j : ℕ}, 1 ≤ i → 1 ≤ j → i + j + 1 = h → ¬ A h ≤ A i + A j
  bound : ∀ n : ℕ, 0 ≤ up + n • A 6
  eqThree : A 3 = up
  negSix : A 6 < 0
  fuzzy : ∀ {h : ℕ}, fuzzySize h → (¬ 0 ≤ A h) ∧ (¬ A h ≤ 0)
  positive : ∀ {h : ℕ}, 1 ≤ h → h ≤ 46 → h ≠ 6 → h ≠ 12 → ¬ fuzzySize h → 0 < A h
  fuzzyPair : ∀ {x y : ℕ}, fuzzySize x → fuzzySize y → x ≤ y → 45 ≤ x + y → ¬ A x + A y ≤ 0
  sixPair : ∀ {y : ℕ}, 39 ≤ y → y ≤ 46 → ¬ A 6 + A y ≤ 0
  eqNine : A 9 = up
  eqTwelve : A 12 = 0
  eqEighteen : A 18 + A 6 = 0
  eqTwentyFour : A 24 + 2 • A 6 = 0
  comparison : ∀ {h : ℕ}, comparisonSize h → ¬ A h ≤ up
  twiceThirty : ¬ A 30 + A 30 ≤ up

theorem fuzzySize_small {h : ℕ} (hf : fuzzySize h) : h ≤ 46 ∧ h ≠ 12 ∧ (43 ≤ h → h = 46) := by
  unfold fuzzySize at hf
  omega

theorem finiteSplit {h : ℕ} (hh : 1 ≤ h) (hs : h ≤ 46) (hf : ¬ fuzzySize h)
    (hc : ¬ comparisonSize h) (h3 : h ≠ 3) (h6 : h ≠ 6) (h9 : h ≠ 9) (h12 : h ≠ 12)
    (h18 : h ≠ 18) (h24 : h ≠ 24) (h30 : h ≠ 30) :
    5 ≤ h ∧ h - 4 ≠ 6 ∧ ¬ fuzzySize (h - 4) := by
  unfold fuzzySize at *
  unfold comparisonSize at hc
  omega

end HeapBudget

#print axioms HeapBudget.fuzzySize
#print axioms HeapBudget.comparisonSize
#print axioms HeapBudget.HeapFacts
#print axioms HeapBudget.fuzzySize_small
#print axioms HeapBudget.finiteSplit
