import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The four symbols form the Klein group. Each coordinate of an ordered
diagonal has a nonzero difference and one bit choosing the third symbol. -/

noncomputable section
namespace FourPerm

abbrev V := Fin 2 × Fin 2
abbrev X (d : ℕ) := Fin d → V
abbrev NZ := {v : V // v ≠ 0}
abbrev Dir (d : ℕ) := Fin d → NZ
abbrev Mask (d : ℕ) := Fin d → Fin 2

variable {d : ℕ}

def turn (v : V) : V := (v.2, v.1 + v.2)
def vec (h : Dir d) : X d := fun i => (h i).val
def rot (h : Dir d) : X d := fun i => turn (h i).val
def frag (h : Dir d) (t : Mask d) : X d :=
  fun i => if t i = 0 then 0 else (h i).val

def Poly (A : X d → ℝ) : Prop :=
  (∀ x, 0 ≤ A x) ∧ (∀ (x : X d) (i : Fin d), ∑ v : V, A (Function.update x i v) = 1)

def score (d : ℕ) (a : ℝ) : ℝ :=
  (6:ℝ)^d / 16 + 2^d * (a-1/4) / 2 + (-2)^d * (a-1/4)^2

def opposite (A : X d → ℝ) (x : X d) : ℝ :=
  ∑ h : Dir d, ∑ t : Mask d, A (x + frag h t) * A (x + vec h + frag h t)

def pair (A : X d → ℝ) (h : Dir d) (x : X d) : ℝ := A x * A (x + vec h)

def ordered (A : X d → ℝ) : ℝ :=
  ∑ h : Dir d, ∑ x : X d, ∑ t : Mask d,
    pair A h x * pair A h (x + rot h + frag h t)

def permanent (A : X d → ℝ) : ℝ := ordered A / 24

def latin (x : X d) : ℝ := if ∑ i, x i = 0 then 1 else 0

theorem V_twice (x : V) : x + x = 0 := by
  revert x
  decide

theorem X_twice (x : X d) : x + x = 0 := by
  funext i
  exact V_twice (x i)

end FourPerm

#print axioms FourPerm.V
#print axioms FourPerm.X
#print axioms FourPerm.NZ
#print axioms FourPerm.Dir
#print axioms FourPerm.Mask
#print axioms FourPerm.turn
#print axioms FourPerm.vec
#print axioms FourPerm.rot
#print axioms FourPerm.frag
#print axioms FourPerm.Poly
#print axioms FourPerm.score
#print axioms FourPerm.opposite
#print axioms FourPerm.pair
#print axioms FourPerm.ordered
#print axioms FourPerm.permanent
#print axioms FourPerm.latin
#print axioms FourPerm.V_twice
#print axioms FourPerm.X_twice
