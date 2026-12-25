import VoteGrid
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card

namespace RigidVote

abbrev Grid (r : ℕ) := Fin r × Fin r
abbrev Panel (r : ℕ) := Finset (Grid r)

/-- Coalitions are represented by the set of cell voters and the
presence or absence of the distinguished player g. -/
structure Game (r : ℕ) where
  alone : Panel r → Prop
  plus : Panel r → Prop

variable {r : ℕ}

def Weighted (G : Game r) : Prop :=
  ∃ (W : Grid r → ℤ) (g Q : ℤ), 0 < g ∧ 0 < Q ∧ (∀ p, g ≤ W p) ∧
    (∀ s, G.alone s ↔ Q ≤ ∑ p ∈ s, W p) ∧
    (∀ s, G.plus s ↔ Q ≤ (∑ p ∈ s, W p) + g)

def Least (G : Game r) : Prop :=
  ∀ s p, p ∉ s → G.plus s → G.alone (insert p s)

def MinimalWith (G : Game r) (s : Panel r) : Prop :=
  G.plus s ∧ (∀ t ⊆ s, ¬ G.alone t) ∧ (∀ t ⊂ s, ¬ G.plus t)

/-- A sufficient condition for absence of dummies, with all players
covered by minimal winning coalitions containing g. -/
def Cover (G : Game r) : Prop :=
  (∃ s, MinimalWith G s) ∧ ∀ p, ∃ s, p ∈ s ∧ MinimalWith G s

def Almost (G : Game r) : Prop :=
  ∃ (v : Grid r → ℝ) (g q a : ℝ),
    (∀ s, G.alone s ↔ q ≤ ∑ p ∈ s, v p) ∧
    (∀ s, G.plus s ↔ q ≤ (∑ p ∈ s, v p) + g) ∧
    ∀ s, MinimalWith G s → (∑ p ∈ s, v p) + g = a

def Swing (G : Game r) (s : Panel r) : Prop :=
  ¬ G.alone s ∧ G.plus s

def tally {n : ℕ} (A : Fin n → Panel r) (p : Grid r) : ℕ :=
  ∑ a, if p ∈ A a then 1 else 0

/-- The n positions on either side are indexed, so repetitions are allowed. -/
def Certificate (G : Game r) (n : ℕ) : Prop :=
  ∃ A B : Fin n → Panel r, (∀ p, tally A p = tally B p) ∧
    (∀ a, G.plus (A a)) ∧ (∀ b, ¬ G.alone (B b)) ∧
    ¬ ((∀ a, Swing G (A a)) ∧ (∀ b, Swing G (B b)))

end RigidVote

#print axioms RigidVote.Grid
#print axioms RigidVote.Panel
#print axioms RigidVote.Game
#print axioms RigidVote.Weighted
#print axioms RigidVote.Least
#print axioms RigidVote.MinimalWith
#print axioms RigidVote.Cover
#print axioms RigidVote.Almost
#print axioms RigidVote.Swing
#print axioms RigidVote.tally
#print axioms RigidVote.Certificate
