import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-! Subsystems and generating rank, with the diagonal completion convention. -/
namespace TripleBurn

abbrev F := ZMod 3
abbrev Op (X : Type) := X → X → X

variable {X : Type}

/-- A Steiner quasigroup. The third point of the block on a distinct pair is its product. -/
structure Steiner (s : Op X) : Prop where
  idem : ∀ x, s x x = x
  comm : ∀ x y, s x y = s y x
  cancel : ∀ x y, s x (s x y) = y

def Closed (s : Op X) (U : Set X) : Prop := ∀ x ∈ U, ∀ y ∈ U, s x y ∈ U

def Generates (s : Op X) (U A : Set X) : Prop :=
  A ⊆ U ∧ ∀ C : Set X, Closed s C → A ⊆ C → U ⊆ C

/-- Least size of a set whose closure fills the subsystem U. -/
def Rank (s : Op X) (U : Set X) (n : ℕ) : Prop :=
  (∃ A : Finset X, A.card ≤ n ∧ Generates s U A) ∧
  ∀ A : Finset X, Generates s U A → n ≤ A.card

def MaxProper (s : Op X) (U : Set X) : Prop :=
  Closed s U ∧ U ≠ Set.univ ∧
  ∀ C : Set X, Closed s C → U ⊆ C → C ≠ Set.univ → C = U

def Nondegenerate (s : Op X) (n : ℕ) : Prop :=
  Rank s Set.univ n ∧ ∀ U : Set X, MaxProper s U → Rank s U (n - 1)

def affine {V : Type} [AddCommGroup V] : Op V := fun x y => -x - y

/-- Vertical triples and a constant label sum c on all lifted nonvertical triples. -/
def triple [DecidableEq X] (s : Op X) (c : F) : Op (X × F) :=
  fun x y => (s x.1 y.1, (if x.1 = y.1 then 0 else c) - x.2 - y.2)

def above (U : Set X) : Set (X × F) := {p | p.1 ∈ U}

def SectionSum (s : Op X) (U : Set X) (f : X → F) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, x ≠ y → f x + f y + f (s x y) = 1

end TripleBurn

#print axioms TripleBurn.F
#print axioms TripleBurn.Op
#print axioms TripleBurn.Steiner
#print axioms TripleBurn.Closed
#print axioms TripleBurn.Generates
#print axioms TripleBurn.Rank
#print axioms TripleBurn.MaxProper
#print axioms TripleBurn.Nondegenerate
#print axioms TripleBurn.affine
#print axioms TripleBurn.triple
#print axioms TripleBurn.above
#print axioms TripleBurn.SectionSum
