import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Zero counts before successive ones. The first rank has index zero. -/
namespace BinomialRows.Cubic

open Finset

def Moments (r : ℕ) (P Q : ℕ → ℕ) : Prop :=
  (∑ i ∈ range r, P i) = (∑ i ∈ range r, Q i) ∧
  (∑ i ∈ range r, i * P i) = (∑ i ∈ range r, i * Q i) ∧
  (∑ i ∈ range r, P i ^ 2) = (∑ i ∈ range r, Q i ^ 2)

def Fits (r N : ℕ) (P : ℕ → ℕ) : Prop :=
  (∀ i, i < r → P i ≤ N) ∧ (∀ i, i + 1 < r → P i ≤ P (i+1))

def Spaced (r N : ℕ) (P : ℕ → ℕ) : Prop :=
  (∀ i, i < r → 1 ≤ P i ∧ P i < N) ∧ (∀ i, i + 1 < r → P i + 3 ≤ P (i+1))

end BinomialRows.Cubic
