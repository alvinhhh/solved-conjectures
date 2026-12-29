import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Qutrit
open Matrix

abbrev State := Matrix (Fin 3) (Fin 3) ℂ

/-- For a Hermitian matrix these are the three real eigenvalues, with multiplicity. -/
def entropy (A : State) : ℝ :=
  (A.charpoly.roots.map (fun z => -z.re * Real.log z.re)).sum

/-- Formula (3.5). Interchanging the inputs gives (3.6). -/
def mix (t : ℝ) (A B : State) : State :=
  (t : ℂ) • A + ((1-t : ℝ) : ℂ) • B -
    (Complex.I * (Real.sqrt (t * (1-t)) : ℂ)) • (A * B - B * A)

def gain (A B : State) (t : ℝ) : ℝ :=
  entropy (mix t A B) + entropy (mix t B A) - entropy A - entropy B

/-- The inputs occur at (1,0) and (−1,0). The output pair uses antipodal
parameters on the same circle. -/
def mat (u v : ℝ) : State :=
  !![1/6 - (u:ℂ)/24, (v:ℂ)/144 + (u:ℂ)/24 * Complex.I, (v:ℂ)/144 + (u:ℂ)/48 * Complex.I;
     (v:ℂ)/144 - (u:ℂ)/24 * Complex.I, 1/3 + (u:ℂ)/24, (v:ℂ)/144 + (u:ℂ)/24 * Complex.I;
     (v:ℂ)/144 - (u:ℂ)/48 * Complex.I, (v:ℂ)/144 - (u:ℂ)/24 * Complex.I, 1/2]

def poly (u v x : ℝ) : ℝ :=
  let a := x - (1/6-u/24)
  let b := x - (1/3+u/24)
  let c := x - 1/2
  let w := v/144
  a*b*c - (a+c)*(w^2+(u/24)^2) - b*(w^2+(u/48)^2) - 2*w^3

def left : State := mat 1 0
def right : State := mat (-1) 0

end Qutrit
