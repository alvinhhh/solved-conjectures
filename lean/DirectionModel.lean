import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CriticalDirection
open Set

def F (x : ℝ) : ℝ := (Real.exp x - 1) / x
def Fp (x : ℝ) : ℝ := (x * Real.exp x - (Real.exp x - 1)) / x ^ 2
def phi (x y : ℝ) : ℝ := (y * F x + x * F y - 2) / (F x + F y)
def first (x y : ℝ) : ℝ :=
  (y - x) * Fp x * F y + (F x + F y) * F y + 2 * Fp x
def L (c x y : ℝ) : ℝ := first x y + c * first y x
def Feasible (c : ℝ) : Prop := ∀ x y : ℝ, 0 < x → x < y → 0 ≤ L c x y
def leftBound : ℝ := 10663648278537377689 / 10^18
def rightBound : ℝ := 10663648278537377690 / 10^18

theorem F_pos {x : ℝ} (hx : 0 < x) : 0 < F x :=
  div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)) hx

theorem F_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt F (Fp x) x := by
  refine (((Real.hasDerivAt_exp x).sub_const 1).div (hasDerivAt_id' x) hx.ne').congr_deriv ?_
  unfold Fp
  ring

theorem line_deriv {x y c t : ℝ} (hx : 0 < x + t) (hy : 0 < y + c*t) :
    HasDerivAt (fun z => phi (x + z) (y + c*z))
      (L c (x+t) (y+c*t) / (F (x+t) + F (y+c*t))^2) t := by
  have X : HasDerivAt (fun z => x + z) 1 t := (hasDerivAt_id' t).const_add x
  have Y : HasDerivAt (fun z => y + c*z) c t := by
    simpa using ((hasDerivAt_id' t).const_mul c).const_add y
  have a := (F_deriv hx).comp t X
  have b := (F_deriv hy).comp t Y
  have h := (((Y.mul a).add (X.mul b)).sub_const 2).div (a.add b)
    (add_pos (F_pos hx) (F_pos hy)).ne'
  refine h.congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, L, first]
  congr 1
  ring

#print axioms F_pos
#print axioms F_deriv
#print axioms line_deriv
end CriticalDirection
