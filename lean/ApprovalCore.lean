import Mathlib.Topology.Sion
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace ApprovalBound

noncomputable section
open Finset

variable {I C : Type} [Fintype I] [Fintype C]

/-- A finite, normalized electorate. -/
structure Masses (I : Type) [Fintype I] where
  val : I → ℝ
  pos : ∀ i, 0 < val i
  total : ∑ i, val i = 1

def delta : ℝ := 5 / 18

theorem delta_pos : 0 < delta := by norm_num [delta]

def lot (X : Type) [Fintype X] : Set (X → ℝ) :=
  {q | (∀ x, 0 ≤ q x) ∧ ∑ x, q x = 1}

variable (A : I → Finset C)

/-- Approval utility, allowing a fractional allocation. -/
def utility (x : C → ℝ) (i : I) := ∑ c ∈ A i, x c

/-- The voters who approve this candidate. -/
def backing [DecidableEq C] (c : C) : Finset I := univ.filter fun i => c ∈ A i

def score [DecidableEq C] (w : I → ℝ) (c : C) := ∑ i ∈ backing A c, w i

/-- Weights, a supporting lottery and scaled reciprocal coverages. -/
structure Ticket [DecidableEq C] (μ : Masses I) where
  L : ℝ
  q : C → ℝ
  w : I → ℝ
  f : I → ℝ
  L_one : 1 ≤ L
  lottery : q ∈ lot C
  cover : ∀ i, 1 ≤ L * utility A q i
  eq_mass : ∀ i, L * utility A q i * f i = μ.val i
  f_pos : ∀ i, 0 < f i
  floor : ∀ i, delta * L * f i ≤ w i
  total : ∑ i, w i = L * (1 - delta + delta * ∑ i, f i)
  price : ∀ c, score A w c ≤ 1
  support : ∀ c, 0 < q c → score A w c = 1

variable [DecidableEq C]

def absent (W : Finset C) : Finset I := univ.filter fun i => Disjoint (A i) W

def fresh (W : Finset C) (c : C) : Finset I := (absent A W).filter fun i => c ∈ A i

def gain (μ : Masses I) (W : Finset C) (c : C) := ∑ i ∈ fresh A W c, μ.val i

def represented (μ : Masses I) (W : Finset C) := 1 - ∑ i ∈ absent A W, μ.val i

/-- Each individual entry is capped at one. -/
def Fractional (k : ℕ) (x : C → ℝ) : Prop :=
  (∀ c, 0 ≤ x c ∧ x c ≤ 1) ∧ ∑ c, x c = (k : ℝ)

def JR (μ : Masses I) (W : Finset C) : Prop :=
  ∀ S : Finset I, (1 : ℝ) ≤ W.card * ∑ i ∈ S, μ.val i →
    (∃ c, ∀ i ∈ S, c ∈ A i) → ∃ i ∈ S, ∃ c ∈ W, c ∈ A i

def Efficient (W : Finset C) : Prop :=
  ∀ x : C → ℝ, Fractional W.card x →
    ∃ i, utility A x i - ((A i ∩ W).card : ℝ) ≤ 8 / 9

def Solves (μ : Masses I) (l : List C) : Prop :=
  l.Nodup ∧ l.toFinset = univ ∧ ∀ k : ℕ, k ≤ l.length →
    JR A μ (l.take k).toFinset ∧ Efficient A (l.take k).toFinset

end
end ApprovalBound
