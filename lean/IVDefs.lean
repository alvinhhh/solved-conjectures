import SSIScore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Simple games on labelled voters and their two power vectors. -/
noncomputable section
namespace Inverse
open Finset SSI

variable {α : Type} [DecidableEq α]

def Binary (f : Game α) : Prop := ∀ S, f S = 0 ∨ f S = 1

def curve (U : Finset α) (f : Game α) (t : ℝ) : ℝ :=
  ∑ S ∈ U.powerset, mass U (fun _ => t) S * f S

def influence (U : Finset α) (f : Game α) : ℝ :=
  ∑ i ∈ U, curve U (diff i f) (1 / 2)

def target (a b i : α) : ℝ := if i = a then 3 / 4 else if i = b then 1 / 4 else 0

def Grid (n : ℕ) (x : ℝ) : Prop := ∃ j : ℤ, x * 2 ^ n = j

variable [Fintype α]

def Simple (f : Game α) : Prop :=
  Monotone f ∧ Binary f ∧ f ∅ = 0 ∧ f univ = 1

def raw (f : Game α) (i : α) : ℝ := curve univ (diff i f) (1 / 2)

def bz (f : Game α) (i : α) : ℝ := raw f i / ∑ j, raw f j

def distance (a b : α) (p : α → ℝ) : ℝ := ∑ i, |p i - target a b i|

end Inverse

#print axioms Inverse.Binary
#print axioms Inverse.curve
#print axioms Inverse.influence
#print axioms Inverse.target
#print axioms Inverse.Grid
#print axioms Inverse.Simple
#print axioms Inverse.raw
#print axioms Inverse.bz
#print axioms Inverse.distance
