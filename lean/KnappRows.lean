import KnappWeights

open Finset
noncomputable section
namespace Knapp
variable {α : Type*} [DecidableEq α]
open scoped Classical

/-- One basis of each restriction. The proof allows any such choices. -/
def Selects (G : IntervalGreedoid α) (E : Finset α) (b : Finset α → Finset α) : Prop :=
  ∀ A, A ⊆ E → IsBasis G (b A) A

def cr (G : IntervalGreedoid α) (b : Finset α → Finset α) (A V : Finset α) : ℕ :=
  contractionRank G A (b A) V

/-- A single summand on the right at degree r - k after x = 1 + t, y = 1. -/
def rowTerm (G : IntervalGreedoid α) (E : Finset α) (b : Finset α → Finset α)
    (k : ℕ) (A V : Finset α) : ℤ :=
  if cr G b A (E \ A) - cr G b A V = rank G E - k then
    alt G (rank G A) A * (-1 : ℤ) ^ (V.card - cr G b A V)
  else 0

def countAt (G : IntervalGreedoid α) (E : Finset α) (k : ℕ) : ℤ :=
  ∑ U ∈ E.powerset, if G.feasible U ∧ U.card = k then (1 : ℤ) else 0

def convAt (G : IntervalGreedoid α) (E : Finset α) (b : Finset α → Finset α) (k : ℕ) : ℤ :=
  ∑ A ∈ E.powerset, ∑ V ∈ (E \ A).powerset, rowTerm G E b k A V

def CoefficientsAgree (G : IntervalGreedoid α) (E : Finset α) (b : Finset α → Finset α) : Prop :=
  ∀ k, k ≤ rank G E → countAt G E k = convAt G E b k

def MinRank (G : IntervalGreedoid α) (S N : Finset α) (k : ℕ) : Prop :=
  ∀ U, U ⊆ S → (unlocked G N U).Nonempty → k ≤ rank G U

end Knapp
