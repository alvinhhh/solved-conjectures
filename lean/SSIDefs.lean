import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Basic.Real.Basic

noncomputable section

namespace SSI
open Finset

abbrev Game (α : Type) := Finset α → ℝ
abbrev Voters (m : ℕ) := Fin 2 ⊕ (Bool × Fin m)

variable {α : Type}

def W (w : α → ℝ) (S : Finset α) : ℝ := ∑ i ∈ S, w i

/-- The Boolean selects a strict quota when true. -/
abbrev test (s : Bool) (q x : ℝ) : Prop := if s then q < x else q ≤ x

def V (s : Bool) (w : α → ℝ) (q : ℝ) : Game α :=
  fun S => if test s q (W w S) then 1 else 0

def H (w : α → ℝ) (q : ℝ) : Game α := fun S => max (W w S - q) 0

def coeff (n k : ℕ) : ℝ := (k.factorial : ℝ) * (n - 1 - k).factorial / n.factorial

variable [DecidableEq α]

def diff (i : α) (f : Game α) : Game α :=
  fun S => f (insert i S) - f (S.erase i)

def D (A : Finset α) (f : Game α) : Game α := ∑ i ∈ A, diff i f

def R (w : α → ℝ) (q : ℝ) (v : Game α) (A : Finset α) : Game α :=
  W w A • v - D A (H w q)

def mass {K : Type} [CommRing K] (U : Finset α) (x : α → K) (S : Finset α) : K :=
  ∏ i ∈ U, if i ∈ S then x i else 1 - x i

def Z (x : α → ℝ) (i : α) (S : Finset α) : ℝ :=
  if i ∈ S then 1 / x i else -(1 / (1 - x i))

def bump (x : α → ℝ) (B : Finset α) (u : ℝ) : α → ℝ :=
  fun i => x i + if i ∈ B then u else 0

variable [Fintype α]

def avg (x : α → ℝ) (f : Game α) : ℝ :=
  ∑ S ∈ univ.powerset, mass univ x S * f S

/-- The labelled predecessor-set formula for the Shapley value. -/
def phi (f : Game α) (i : α) : ℝ :=
  ∑ S ∈ (univ.erase i).powerset,
    coeff (Fintype.card α) S.card * (f (insert i S) - f S)

def err (w : α → ℝ) (q : ℝ) : ℝ :=
  ∑ i, |phi (V false w q) i - w i|

end SSI

#print axioms SSI.Game
#print axioms SSI.Voters
#print axioms SSI.W
#print axioms SSI.test
#print axioms SSI.V
#print axioms SSI.H
#print axioms SSI.coeff
#print axioms SSI.diff
#print axioms SSI.D
#print axioms SSI.R
#print axioms SSI.mass
#print axioms SSI.Z
#print axioms SSI.bump
#print axioms SSI.avg
#print axioms SSI.phi
#print axioms SSI.err
