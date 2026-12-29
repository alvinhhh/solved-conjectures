import LaminarConsistency
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-! Positive-seat laminar proportionality. Each row type has a set of
approvals and a natural multiplicity. Different rows may have the same
approvals, for example after removing a common candidate. -/

noncomputable section
namespace LaminarConsistency
open Finset
open scoped Classical

variable {B C : Type} [Fintype B] [DecidableEq C]

def pop (p : B → ℕ) : ℕ := ∑ b, p b
def active (A : B → Finset C) (p : B → ℕ) : Finset C :=
  (univ.filter fun b => 0 < p b).biUnion A
def unanimous (A : B → Finset C) (p : B → ℕ) : Prop :=
  ∃ D, ∀ b, 0 < p b → A b = D
def supp (A : B → Finset C) (p : B → ℕ) (c : C) : ℕ :=
  ∑ b, if c ∈ A b then p b else 0

/-- A derivation of a laminar committee. Every leaf has at least one seat. -/
inductive LP : (B → Finset C) → (B → ℕ) → ℕ → Finset C → Prop
  | leaf {A : B → Finset C} {p : B → ℕ} {k : ℕ} {W D : Finset C}
      (hn : 0 < pop p) (hk : 0 < k) (hu : ∀ b, 0 < p b → A b = D)
      (hw : W ⊆ D) (hs : W.card = k) : LP A p k W
  | up {A A' : B → Finset C} {p : B → ℕ} {k : ℕ} {W : Finset C} {c : C}
      (h : LP A' p k W)
      (hd : ¬ unanimous A' p) (hf : c ∉ active A' p)
      (ha : ∀ b, 0 < p b → A b = insert c (A' b)) :
      LP A p (k+1) (insert c W)
  | join {A : B → Finset C} {p q : B → ℕ} {k l : ℕ} {W Z : Finset C}
      (h : LP A p k W) (g : LP A q l Z)
      (hd : Disjoint (active A p) (active A q))
      (hr : pop p * l = pop q * k) :
      LP A (p + q) (k+l) (W ∪ Z)

def Laminar (A : B → Finset C) (p : B → ℕ) (k : ℕ) : Prop :=
  ∃ W, LP A p k W

deriving instance DecidableEq, Fintype for Ballot

inductive Candidate where
  | block (s : Bool) (u : Fin 16)
  | pair (s a : Bool)
  | outer (d : Fin 19)
  | small (f : Fin 11)
  deriving DecidableEq, Fintype

def block (s : Bool) : Finset Candidate := univ.image (Candidate.block s)
def pair (s : Bool) : Finset Candidate := univ.image (Candidate.pair s)

def approval : Ballot → Finset Candidate
  | .core s => block s ∪ pair s
  | .outer s d => insert (.outer d) (block s)
  | .linked s a f => insert (.small f) (insert (.pair s a) (block s))
  | .singleD d => {.outer d}
  | .singleF f => {.small f}

def omitPair (s a : Bool) : Finset Candidate := univ.erase (.pair s a)

end LaminarConsistency
end
