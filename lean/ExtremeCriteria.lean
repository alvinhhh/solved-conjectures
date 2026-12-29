import ExtremeGraph
import ExtremeShift
import ShiftLimit
import Mathlib.Algebra.Group.WithOne.Defs

/-!
# Four criteria on arbitrary semigroups

The labelled-graph test uses a freely adjoined identity. The equivalence
below also works if the source had an identity already.
-/

namespace ExtremeShift

variable {S : Type} [Semigroup S]

theorem word_pow (x : S) (n : ℕ) : (x : WithOne S)^(n+1) = ↑(p x n) := by
  induction n with
  | zero => rw [pow_one]; rfl
  | succ n ih => rw [pow_succ, ih]; rfl

theorem with_one (x y : S) : Shift x y ↔ ShiftLimit.Shift (x : WithOne S) (y : WithOne S) := by
  constructor
  · rintro (rfl | ⟨n,g,h,a,b,c,d⟩)
    · exact ⟨1,1,x,by decide,by simp,by simp,by simp,by simp⟩
    refine ⟨n+1,g,h,Nat.succ_pos _,WithOne.coe_inj.mpr a,WithOne.coe_inj.mpr b,?_,?_⟩
    · rw [word_pow]; exact WithOne.coe_inj.mpr c
    · rw [word_pow]; exact WithOne.coe_inj.mpr d
  rintro ⟨m,g,h,l,a,b,c,d⟩
  cases m with
  | zero => exact False.elim (Nat.lt_irrefl _ l)
  | succ n =>
    rw [word_pow] at c d
    cases g with
    | one => exact Or.inl (WithOne.coe_injective (by simpa only [mul_one,one_mul] using a))
    | coe g =>
      cases h with
      | one => exact Or.inl (WithOne.coe_injective (by simpa only [mul_one,one_mul] using b.symm))
      | coe h =>
        exact Or.inr ⟨n,g,h,WithOne.coe_injective a,WithOne.coe_injective b,
          WithOne.coe_injective c,WithOne.coe_injective d⟩

theorem limit_criterion (x y : S) : Shift x y ↔
    ShiftLimit.Labelled (x : WithOne S) (y : WithOne S) :=
  (with_one x y).trans (ShiftLimit.criterion _ _)

open ExtremeNatural

theorem four_criteria {A : S → Prop} (gen : Generates A) :
    ((∀ x y : S, Natural x y ↔ GreenD x y) ↔ ∀ x, HitsEveryFibre A x) ∧
    ((∀ x y : S, Natural x y) ↔ Rectangular S) ∧
    ((∀ x y : S, Natural x y → x = y) ↔ LocalCentral S) ∧
    ((∀ x y : S, Shift x y) ↔
      ∀ x y : S, ShiftLimit.Labelled (x : WithOne S) (y : WithOne S)) :=
  ⟨forall_congr' (fun x => (fibre_test gen x).symm),
   ExtremeNatural.universal_iff, diagonal_iff,
   forall_congr' (fun x => forall_congr' (limit_criterion x))⟩

end ExtremeShift
