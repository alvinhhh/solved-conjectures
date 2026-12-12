import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Block families, coverage by finite words, and averages over uniform slices. -/

namespace SteinerTime
open Finset Filter
open scoped BigOperators Topology
noncomputable section
universe u
variable {α : Type u} [Fintype α] [DecidableEq α]
abbrev Family (α : Type u) := Finset (Finset α)
def sizeR (α : Type u) [Fintype α] : ℝ := Fintype.card α
def full (α : Type u) [Fintype α] (s : ℕ) : Family α :=
  (univ : Finset α).powersetCard s
def through (D : Family α) (E : Finset α) : ℕ := (D.filter (E ⊆ ·)).card
def hits (D : Family α) (E : Finset α) : ℕ :=
  (D.filter fun L => ¬ Disjoint L E).card
def hit (D : Family α) (E : Finset α) : ℝ := (hits D E : ℝ) / D.card
def fair (D : Family α) (p : ℝ) : Prop :=
  D.Nonempty ∧ 0 < p ∧ ∀ x : α, hit D {x} = p
structure Steiner (D : Family α) (s : ℕ) : Prop where
  small : 3 ≤ s
  proper : s < Fintype.card α
  uniform : ∀ L ∈ D, L.card = s
  pair : ∀ P : Finset α, P.card = 2 → through D P = 1

def prob (α : Type u) [Fintype α] (s : ℕ) : ℝ := (s : ℝ) / sizeR α
def rep (α : Type u) [Fintype α] (s : ℕ) : ℝ := (sizeR α - 1) / ((s : ℝ) - 1)
def tau (α : Type u) [Fintype α] (s : ℕ) : ℝ := ((s : ℝ) - 2) / (sizeR α - 2)

def missWord (α : Type u) (m : ℕ) (w : Fin m → Finset α) (x : α) : Prop :=
  ∀ i, x ∉ w i
def tail (D : Family α) (M : Finset α) (m : ℕ) : ℝ := by
  classical
  exact (((Fintype.piFinset fun _ : Fin m => D).filter
    (fun w => ∃ x ∈ M, missWord α m w x)).card : ℝ) / (D.card : ℝ)^m
def mean (D : Family α) : ℝ := ∑' m : ℕ, tail D univ m
def exactTime (D : Family α) (M : Finset α) : ℝ :=
  ∑ E ∈ M.powerset with E.Nonempty, (-1 : ℝ)^(E.card+1) / hit D E

def harmR (n : ℕ) (j : ℕ) : ℝ := ∑ i ∈ range n, 1 / ((i:ℝ)+1)^j
def center (n : ℕ) : ℝ :=
  (harmR n 1)^2 - 3 * harmR n 1 + 1 + harmR n 2
def scaledGap (D : Family α) (s : ℕ) : ℝ :=
  prob α s * (mean D - mean (full α s))
def ratio (D : Family α) (s : ℕ) : ℝ :=
  6 * (rep α s)^2 * scaledGap D s / (tau α s * (Real.log (sizeR α))^2)

def avg (k : ℕ) (f : Finset α → ℝ) : ℝ :=
  (∑ E ∈ full α k, f E) / ((Fintype.card α).choose k : ℝ)
def col (D : Family α) (h : ℕ) (E : Finset α) : ℕ :=
  ∑ L ∈ D, (L ∩ E).card.choose h
def density (D : Family α) (s h : ℕ) : ℝ :=
  (D.card : ℝ) * (s.choose h : ℝ) / ((Fintype.card α).choose h : ℝ)
def saving (D : Family α) (s : ℕ) (E : Finset α) : ℝ :=
  rep α s * (E.card : ℝ) - (hits D E : ℝ)
def truncSaving (D : Family α) (H : ℕ) (E : Finset α) : ℝ :=
  ∑ h ∈ Icc 2 H, (-1:ℝ)^h * (col D h E : ℝ)
def symmSlice (f : Finset α → ℝ) (E : Finset α) := avg E.card f

def subInd (T E : Finset α) : ℝ := if T ⊆ E then 1 else 0
inductive Low (d : ℕ) : (Finset α → ℝ) → Prop
  | atom (T : Finset α) (h : T.card ≤ d) : Low d (subInd T)
  | zero : Low d 0
  | add {f g : Finset α → ℝ} : Low d f → Low d g → Low d (f + g)
  | scale (a : ℝ) {f : Finset α → ℝ} : Low d f → Low d (a • f)
def binEval (d : ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ h ∈ range (d+1), c h * (k.choose h : ℝ)

def leftEnd (n r : ℝ) := Real.log (n / (5 * Real.log r))
def rightEnd (r : ℝ) := 8 * Real.log r

end
end SteinerTime

#print axioms SteinerTime.Family
#print axioms SteinerTime.sizeR
#print axioms SteinerTime.full
#print axioms SteinerTime.through
#print axioms SteinerTime.hits
#print axioms SteinerTime.hit
#print axioms SteinerTime.fair
#print axioms SteinerTime.Steiner
#print axioms SteinerTime.prob
#print axioms SteinerTime.rep
#print axioms SteinerTime.tau
#print axioms SteinerTime.missWord
#print axioms SteinerTime.tail
#print axioms SteinerTime.mean
#print axioms SteinerTime.exactTime
#print axioms SteinerTime.harmR
#print axioms SteinerTime.center
#print axioms SteinerTime.scaledGap
#print axioms SteinerTime.ratio
#print axioms SteinerTime.avg
#print axioms SteinerTime.col
#print axioms SteinerTime.density
#print axioms SteinerTime.saving
#print axioms SteinerTime.truncSaving
#print axioms SteinerTime.symmSlice
#print axioms SteinerTime.subInd
#print axioms SteinerTime.Low
#print axioms SteinerTime.binEval
#print axioms SteinerTime.leftEnd
#print axioms SteinerTime.rightEnd
