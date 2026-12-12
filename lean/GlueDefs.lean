import Glue

/-! Quantities determined by the intrinsic sets of factorization lengths. -/
namespace Gluing

def Cof (A : AddSubmonoid ℕ) : Prop :=
  ∃ h : ℕ, ∀ n ≥ h, n ∈ A

def Two (S : Set ℕ) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, a < b

def Sep (S : Set ℕ) (D : ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a < b → a + D ≤ b

def Bounds (A : AddSubmonoid ℕ) (D : ℕ) : Prop :=
  ∀ n, BoundedGaps (L A n) D

def Sharp (A : AddSubmonoid ℕ) (D : ℕ) : Prop :=
  Bounds A D ∧ (D = 0 ∨ ∃ n, Gap (L A n) D)

def Witness (A : AddSubmonoid ℕ) (D : ℕ) : Prop :=
  ∃ n, Two (L A n) ∧ Sep (L A n) D

def ByGaps (A : AddSubmonoid ℕ) : Prop :=
  ∃ D, Bounds A D ∧ Witness A D

def Extremes (A : AddSubmonoid ℕ) (a b : ℕ) : Prop :=
  Atom A a ∧ Atom A b ∧ ∀ p, Atom A p → a ≤ p ∧ p ≤ b

end Gluing
