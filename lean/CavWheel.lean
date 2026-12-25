import CavBase
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Tauto

/-! Three ratios indexing a row. Cyclic rotation of the ratios preserves the same cells. -/
namespace BinaryTrade

variable {F : Type} [Field F] {x y z r c : F}

structure Wheel (x y z : F) : Prop where
  ab : y * (1+x) = 1
  bc : z * (1+y) = 1
  ca : x * (1+z) = 1
  diff : x ≠ y

def cells (x y z r c : F) : Prop :=
  r ≠ 0 ∧ (c = x*r ∨ c = y*r ∨ c = z*r)

def alternate (r c : F) := (r⁻¹ + c⁻¹)⁻¹

theorem Wheel.nz (h : Wheel x y z) : x ≠ 0 :=
  left_ne_zero_of_mul_eq_one h.ca

theorem Wheel.plus (h : Wheel x y z) : 1+x ≠ 0 :=
  right_ne_zero_of_mul_eq_one h.ab

theorem Wheel.turn (h : Wheel x y z) : Wheel y z x := by
  refine ⟨h.bc, h.ca, h.ab, ?_⟩
  intro e
  have f := h.bc
  rw [← e] at f
  exact h.diff (add_left_cancel (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h.ab)
    (h.ab.trans f.symm)))

theorem cells_turn : cells x y z r c ↔ cells y z x r c := by
  unfold cells
  tauto

variable [CharP F 2]

theorem Wheel.link (h : Wheel x y z) : y*x = 1+y := by
  have a := h.ab
  rw [mul_add, mul_one] at a
  rw [← a, add_comm (y + y*x), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

theorem Wheel.exclusion (h : Wheel x y z) : 1+z ≠ x*x := by
  intro eq
  have d : (1+x)^2 = z := by
    rw [CharTwo.add_sq, one_pow, sq, ← eq, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have a : x * (1+x) = 1 := by
    apply mul_right_cancel₀ h.plus
    rw [mul_assoc, ← sq, d, h.turn.turn.link, one_mul]
  exact h.diff (mul_right_cancel₀ h.plus (a.trans h.ab.symm))

theorem wheel_exists (hn : x * (1+x) ≠ 0) (he : x * (1+x) ≠ 1) :
    ∃ y z, Wheel x y z := by
  have hx : x ≠ 0 := left_ne_zero_of_mul hn
  have hb : 1+x ≠ 0 := right_ne_zero_of_mul hn
  refine ⟨(1+x)⁻¹,(1+x)/x,inv_mul_cancel₀ hb,?_,?_,?_⟩
  · have f : (1+x) * (1+(1+x)⁻¹) = x := by
      rw [mul_add, mul_one, mul_inv_cancel₀ hb, add_comm (1+x),
        ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    rw [div_mul_eq_mul_div, f, div_self hx]
  · rw [mul_add, mul_one, mul_div_cancel₀ _ hx, add_comm (1 : F),
      ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · intro e
    exact he ((congrArg (fun a => a * (1+x)) e).trans (inv_mul_cancel₀ hb))

omit [CharP F 2] in
theorem Wheel.back (h : Wheel x y z) : (1+z) * (x*r) = r := by
  rw [← mul_assoc, mul_comm (1+z), h.ca, one_mul]

omit [CharP F 2] in
theorem Wheel.forward (h : Wheel x y z) : x * ((1+z)*r) = r := by
  rw [← mul_assoc, h.ca, one_mul]

theorem Wheel.shift (h : Wheel x y z) : r + x*r = z * (x*r) := by
  rw [← mul_assoc, mul_comm z x, h.turn.turn.link, add_mul, one_mul]

theorem Wheel.other (h : Wheel x y z) : alternate r (x*r) = r + y*r := by
  unfold alternate
  have ix : x⁻¹ = 1+z := (eq_inv_of_mul_eq_one_right h.ca).symm
  have iz : z⁻¹ = 1+y := (eq_inv_of_mul_eq_one_right h.bc).symm
  rw [mul_inv, ix, add_mul, one_mul, CharTwo.add_cancel_left, mul_inv, iz,
    inv_inv, add_mul, one_mul]

end BinaryTrade

#print axioms BinaryTrade.Wheel
#print axioms BinaryTrade.cells
#print axioms BinaryTrade.alternate
#print axioms BinaryTrade.Wheel.nz
#print axioms BinaryTrade.Wheel.plus
#print axioms BinaryTrade.Wheel.turn
#print axioms BinaryTrade.cells_turn
#print axioms BinaryTrade.Wheel.link
#print axioms BinaryTrade.Wheel.exclusion
#print axioms BinaryTrade.wheel_exists
#print axioms BinaryTrade.Wheel.back
#print axioms BinaryTrade.Wheel.forward
#print axioms BinaryTrade.Wheel.shift
#print axioms BinaryTrade.Wheel.other
