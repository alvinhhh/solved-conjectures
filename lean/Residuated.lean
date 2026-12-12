import Std

/-! The open problem following Theorem 3 of Piciu, Dan and Chirteș (2019), p. 217. -/
namespace PiciuDanChirtes

/-- The order and operations in Definition 1. -/
structure Algebra (α : Type) where
  le : α → α → Prop
  bot : α
  top : α
  join : α → α → α
  meet : α → α → α
  mul : α → α → α
  imp : α → α → α

variable {α : Type} (L : Algebra α)

structure Residuated : Prop where
  refl : ∀ x, L.le x x
  antisymm : ∀ x y, L.le x y → L.le y x → x = y
  trans : ∀ x y z, L.le x y → L.le y z → L.le x z
  bounds : ∀ x, L.le L.bot x ∧ L.le x L.top
  lub : ∀ x y z, L.le (L.join x y) z ↔ L.le x z ∧ L.le y z
  glb : ∀ x y z, L.le z (L.meet x y) ↔ L.le z x ∧ L.le z y
  assoc : ∀ x y z, L.mul (L.mul x y) z = L.mul x (L.mul y z)
  comm : ∀ x y, L.mul x y = L.mul y x
  unit : ∀ x, L.mul x L.top = x ∧ L.mul L.top x = x
  adj : ∀ a x y, L.le (L.mul a x) y ↔ L.le a (L.imp x y)

def ProductMeet : Prop :=
  ∀ x y, L.mul (L.imp x y) (L.imp y x) = L.meet (L.imp x y) (L.imp y x)

/-- Definition 3, without using the characterization in Theorem 1. -/
def Combined : Prop :=
  ∀ x y, L.meet x y =
    L.join (L.mul x (L.imp (L.imp y x) (L.imp x y)))
           (L.mul y (L.imp (L.imp x y) (L.imp y x)))

namespace Six

abbrev E := Fin 6

/-- The natural order with just the comparison between 1 and 2 removed. -/
def below (x y : E) : Prop := x ≤ y ∧ ¬ (x = 1 ∧ y = 2)
instance (x y : E) : Decidable (below x y) := by unfold below; infer_instance

def exampleL : Algebra E where
  le := below
  bot := 0
  top := 5
  join x y := if below x y then y else if below y x then x else 3
  meet x y := if below x y then x else if below y x then y else 0
  mul x y := if x = 5 then y else if y = 5 then x else if x = 4 ∧ y = 4 then 4 else 0
  imp x y := if x = 5 then y else if below x y then 5 else if x = 4 then 3 else 4

set_option maxHeartbeats 1000000 in
theorem laws : Residuated exampleL := by
  constructor <;> unfold exampleL <;> decide +kernel

theorem equality : ProductMeet exampleL := by
  unfold ProductMeet exampleL
  decide +kernel

theorem failure : ¬ Combined exampleL := by
  intro h
  have eq : (0 : E) = 3 := h 1 2
  exact absurd eq (by decide)

end Six

theorem open_problem : ∃ (α : Type) (A : Algebra α),
    Residuated A ∧ ProductMeet A ∧ ¬ Combined A :=
  ⟨Six.E, Six.exampleL, Six.laws, Six.equality, Six.failure⟩

end PiciuDanChirtes
