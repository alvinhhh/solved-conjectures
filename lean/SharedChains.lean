import SharedModel
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace OrderCover
open Finset

variable {α : Type} [DecidableEq α]

abbrev ChainRow (α : Type) := List α × List α × List α

def fullRow (r : ChainRow α) := r.1 ++ r.2.1 ++ r.2.2

def goodRow (C : Finset α) (r : ChainRow α) : Prop :=
  (fullRow r).Nodup ∧ (fullRow r).toFinset = C ∧ r.1.length = r.2.2.length

def levelSet (r : ChainRow α) (t : ℕ) :=
  (r.1 ++ r.2.1.take t).toFinset

def rowWeight (f : Finset α → ℕ) (r : ChainRow α) :=
  ∑ t ∈ range (r.2.1.length + 1), f (levelSet r t)

def Decomposes (C : Finset α) (P : List (ChainRow α)) : Prop :=
  (∀ r ∈ P, goodRow C r) ∧
  ∀ f : Finset α → ℕ, (P.map (rowWeight f)).sum = ∑ S ∈ C.powerset, f S

end OrderCover
