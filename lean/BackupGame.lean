import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Finite capture strategies with optional attacks. A position is recorded at
the start of a cops' turn. An inactive label can never re-enter play. -/
namespace Backup
open Finset

variable {V I : Type} [DecidableEq I] {G : SimpleGraph V}

/-- Both players can pass. -/
def Near (G : SimpleGraph V) (x y : V) : Prop := x = y ∨ G.Adj x y

theorem Near.refl (G : SimpleGraph V) (x : V) : Near G x x := Or.inl rfl

theorem Near.symm {x y : V} (h : Near G x y) : Near G y x :=
  h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)

/-- After moving from v to w the robber may eliminate a single cop on w. -/
def Reply (attack : Bool) (S T : Finset I) (q : I → V) (v w : V) : Prop :=
  T = S ∨ (attack = true ∧ v ≠ w ∧ ∃ i ∈ S, q i = w ∧ T = S.erase i)

/-- The cops have a well-founded strategy tree. The first constructor covers
a hit now or on the next cop move. The second accepts all legal answers. -/
inductive Win (G : SimpleGraph V) (attack : Bool) :
    Finset I → (I → V) → V → Prop where
  | take {S : Finset I} {p : I → V} {v : V} (i : I) (hi : i ∈ S) (h : Near G (p i) v) : Win G attack S p v
  | play {S : Finset I} {p : I → V} {v : V} (q : I → V) (move : ∀ i ∈ S, Near G (p i) (q i))
      (next : ∀ w, Near G v w → ∀ T, Reply attack S T q v w → Win G attack T q w) :
      Win G attack S p v

/-- No attack is possible at the initial placement. -/
def Wins (G : SimpleGraph V) (attack : Bool) (m : ℕ) : Prop :=
  ∃ p : Fin m → V, ∀ v, Win G attack univ p v

def Exact (G : SimpleGraph V) (attack : Bool) (m : ℕ) : Prop :=
  Wins G attack m ∧ ∀ j, j < m → ¬ Wins G attack j

/-- A two-move threat includes either player staying put. -/
def Threat (G : SimpleGraph V) (x y : V) : Prop :=
  ∃ w, Near G x w ∧ Near G w y

/-- Local hypotheses for evasion. The zones may contain extra sites, as long
as they are disjoint at each point. A threatened branch is charged to one
of the two kinds of guards or counted in a bounded neighbourhood. -/
structure Shelter (G : SimpleGraph V) (k : ℕ) where
  points : Finset V
  many : 4*k*k ≤ points.card
  start : ∀ x, ∃ F : Finset V, F.card ≤ 2*k ∧ ∀ v ∈ points, Near G x v → v ∈ F
  line : V → Fin k → V
  zone : V → Fin k → V → Prop
  post : ∀ v ∈ points, ∀ i, G.Adj v (line v i)
  contains : ∀ v ∈ points, ∀ i x, x ≠ v → Near G x (line v i) → zone v i x
  disjoint : ∀ v ∈ points, ∀ i j x, zone v i x → zone v j x → i = j
  exits : ∀ v ∈ points, ∀ i, ∃ F : Finset V, 2*k ≤ F.card ∧ F ⊆ points ∧
    (∀ w ∈ F, Near G (line v i) w) ∧
    (∀ x, x ≠ line v i → ∀ w ∈ F, ∀ z ∈ F, Near G x w → Near G x z → w = z)
  routes : ∀ v ∈ points, ∀ i, ∃ F : Finset V, 4*k ≤ F.card ∧ F ⊆ points ∧
    (∀ w ∈ F, Threat G v w) ∧
    (∀ x, x ≠ v → (zone v i x → Near G x (line v i) ∧ x ≠ line v i) →
      ∃ A : Finset V, A.card ≤ 2 ∧ ∀ w ∈ F, Threat G x w → w ∈ A)

end Backup

#print axioms Backup.Near
#print axioms Backup.Near.refl
#print axioms Backup.Near.symm
#print axioms Backup.Reply
#print axioms Backup.Win
#print axioms Backup.Wins
#print axioms Backup.Exact
#print axioms Backup.Threat
#print axioms Backup.Shelter
