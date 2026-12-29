import RankCuts
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Proportionality at common prefixes of strict rankings. A position is
numbered from zero, so testing it against r means looking at the top r names.
The number of voters will be exactly q times the committee size. -/

set_option autoImplicit false

noncomputable section
namespace RankElection
open Finset RankCuts

abbrev Profile (V C : Type) [Fintype C] := V → C ≃ Fin (Fintype.card C)

variable {V C : Type} [Fintype C]

def Top (P : Profile V C) (v : V) (r : ℕ) (x : C) : Prop :=
  (P v x).val < r

def voices (P : Profile V C) (W : Finset C) (S : Finset V) (r : ℕ) : Finset C := by
  classical
  exact W.filter fun x => ∃ v ∈ S, Top P v r x

def PJR (P : Profile V C) (q : ℕ) (W : Finset C) : Prop :=
  ∀ (r ℓ : ℕ) (S : Finset V) (x : C), 1 ≤ ℓ → ℓ * q ≤ S.card →
    x ∉ W → (∀ v ∈ S, Top P v r x) → ℓ ≤ (voices P W S r).card

def JR (P : Profile V C) (q : ℕ) (α : ℝ) (W : Finset C) : Prop :=
  ∀ (r : ℕ) (S : Finset V) (x : C), (∀ v ∈ S, Top P v r x) →
    (∀ v ∈ S, ∀ y ∈ W, ¬ Top P v r y) → (S.card : ℝ) < α * q

def Path [DecidableEq C] (P : Profile V C) (k q : ℕ) (α : ℝ) :
    Finset C → Finset C → Prop :=
  Relation.ReflTransGen fun W T =>
    W.card = k ∧ T.card = k ∧ Swap W T ∧ JR P q α W ∧ JR P q α T

/-- A full assignment, possibly to names not yet approved. For a given
outside challenger only those with an unapproved assignment can be lost. -/
def Assignment (P : Profile V C) (q : ℕ) (W : Finset C) (f : V → C) : Prop :=
  (∀ v, f v ∈ W) ∧
  (∀ y : C, ∀ T : Finset V, (∀ v ∈ T, f v = y) → T.card ≤ q) ∧
  (∀ (r : ℕ) (x : C), x ∉ W → ∀ T : Finset V,
    (∀ v ∈ T, Top P v r x ∧ ¬ Top P v r (f v)) → T.card < q)

end RankElection
