import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Probability.HasLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace HungSample
open MeasureTheory Finset Set
open scoped Classical

/-- Uniform probability on the unit interval. The choice of endpoints is immaterial. -/
def unitLaw : Measure ℝ := volume.restrict (Ioc 0 1)

instance unitProb : IsProbabilityMeasure unitLaw := by
  constructor
  simp [unitLaw]

abbrev sample (μ : Measure ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => μ)

/-- The rank is one-based and counts repeated observations with multiplicity. -/
def rankVal {n : ℕ} (x : Fin n → ℝ) (i : ℕ) : ℝ :=
  sInf {t : ℝ | i ≤ (Finset.univ.filter fun j => x j ≤ t).card}

def rho (μ : Measure ℝ) (n i : ℕ) : ℝ :=
  let m := sample μ n
  let X := fun x : Fin n → ℝ => rankVal x i
  let Y := fun x : Fin n → ℝ => rankVal x (i+1)
  ((∫ x, X x * Y x ∂m) - (∫ x, X x ∂m) * (∫ x, Y x ∂m)) /
  Real.sqrt (((∫ x, X x ^ 2 ∂m) - (∫ x, X x ∂m) ^ 2) *
             ((∫ x, Y x ^ 2 ∂m) - (∫ x, Y x ∂m) ^ 2))

def choiceSet (k a : ℕ) := (Finset.univ : Finset (Fin k)).powersetCard a

def box {k : ℕ} (s : Finset (Fin k)) (u t : ℝ) : Set (Fin k → ℝ) :=
  {x | ∀ j, if j ∈ s then x j < u else t < x j}

def oneCell {k : ℕ} (s : Finset (Fin k)) (j : Fin (k+1)) : Set (Fin (k+1) → ℝ) :=
  {x | (fun l => x (j.succAbove l)) ∈ box s (x j) (x j)}

def pairCell {k : ℕ} (s : Finset (Fin k)) (j : Fin (k+2)) (l : Fin (k+1)) :
    Set (Fin (k+2) → ℝ) :=
  {x | x (j.succAbove l) < x j ∧
    (fun b => x (j.succAbove (l.succAbove b))) ∈ box s (x (j.succAbove l)) (x j)}

end HungSample
