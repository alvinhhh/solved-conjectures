import TwinBase
import Mathlib.Algebra.Field.Basic

namespace TwinTrade

variable {F P : Type} [Field F]

/-- In cycle order the four marked points have positions 0, 2, 1 and m-1. -/
def corner (u : F) (b d : Bool) : F :=
  match b, d with
  | false, false => 0
  | false, true => u
  | true, false => 1
  | true, true => u⁻¹

def Generator (u : F) : Prop :=
  u ≠ 0 ∧ u ^ 2 ≠ 1 ∧ ∀ x : F, x ≠ 0 → ∃ n : ℕ, u ^ n = x

def Moves (e : F ≃ F) (u : F) : Prop :=
  e 0 = 1 ∧ e u⁻¹ = 0 ∧ ∀ x : F, x ≠ 0 → x ≠ u⁻¹ → e x = u * x

def Placed (p : Pattern F P) (u : F) (tag : P → Bool) : Prop :=
  Moves p.nxt u ∧ Function.Injective tag ∧
  ∀ v : P × Bool, p.idx v = corner u (tag v.1) v.2

end TwinTrade

#print axioms TwinTrade.corner
#print axioms TwinTrade.Generator
#print axioms TwinTrade.Moves
#print axioms TwinTrade.Placed
