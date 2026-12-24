import DeficitBase
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Basic

/-! Degree classes in the graph of deleted edges. -/
noncomputable section
open scoped Classical
open Finset
namespace Irr

variable {V I : Type} [Fintype V]

def arc (G : SimpleGraph V) (x y : V) : ℤ :=
  if G.Adj x y then 1 else 0

def valence (G : SimpleGraph V) (x : V) : ℤ := ∑ y, arc G x y

def Admissible (G : SimpleGraph V) : Prop :=
  ∀ x y, x ≠ y → valence G x = valence G y → G.Adj x y

def Parts (C : I → Finset V) : Prop :=
  ∀ x, ∃! i, x ∈ C i

def Cliques (G : SimpleGraph V) (C : I → Finset V) : Prop :=
  ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, x ≠ y → G.Adj x y

def block (G : SimpleGraph V) (l j : ℕ) : Finset V :=
  univ.filter fun x => valence G x + (j : ℤ) + 1 = l

def high (G : SimpleGraph V) (l : ℕ) : Finset V :=
  univ.filter fun x => (l : ℤ) ≤ valence G x

def losses (l : ℕ) (s : ℕ → ℕ) : List ℕ :=
  (List.range l).map (fun j => l - j - s j)

def base (l t : ℕ) : ℤ := 2 * ((l+1).choose 3 : ℤ) + (l : ℤ) * t

def finalSum (l t D : ℕ) : ℤ :=
  2 * ((base l t + Deficit.ceilRoot t D - 3 * (t : ℤ) + 3) / 2)

end Irr

#print axioms Irr.arc
#print axioms Irr.valence
#print axioms Irr.Admissible
#print axioms Irr.Parts
#print axioms Irr.Cliques
#print axioms Irr.block
#print axioms Irr.high
#print axioms Irr.losses
#print axioms Irr.base
#print axioms Irr.finalSum
