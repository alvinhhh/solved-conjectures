import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
`2 ^ n` distinct nonzero elements of order two in an abelian group `G` (finite or
infinite) force an embedded copy of `(ZMod 2) ^ (n + 1)`.
-/

namespace TwinTrade

/-- The elements killed by doubling. -/
private def twoTorsion (G : Type) [AddCommGroup G] : AddSubgroup G where
  carrier := {x | x + x = 0}
  zero_mem' := add_zero 0
  add_mem' := by
    intro a b ha hb
    change a + b + (a + b) = 0
    rw [add_add_add_comm, show a + a = 0 from ha, show b + b = 0 from hb, add_zero]
  neg_mem' := by
    intro a ha
    change -a + -a = 0
    rw [← neg_add, show a + a = 0 from ha, neg_zero]

/-- The vector space version: a family of `2 ^ n` distinct nonzero vectors spans
dimension at least `n + 1`. -/
private theorem cube_of_module {I V : Type} [Fintype I] [AddCommGroup V] [Module (ZMod 2) V]
    {n : ℕ} (hI : Fintype.card I = 2 ^ n) (d : I → V) (hd : Function.Injective d)
    (hn : ∀ i, d i ≠ 0) :
    ∃ f : (Fin (n + 1) → ZMod 2) →ₗ[ZMod 2] V, Function.Injective f := by
  let S : Submodule (ZMod 2) V := Submodule.span (ZMod 2) (Set.range d)
  have finS : Module.Finite (ZMod 2) S :=
    FiniteDimensional.span_of_finite (ZMod 2) (Set.finite_range d)
  have finiteS : Finite S := Module.finite_of_finite (ZMod 2)
  let e : Option I → S := fun o =>
    o.elim 0 fun i => ⟨d i, Submodule.subset_span ⟨i, rfl⟩⟩
  have he : Function.Injective e := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd (congrArg Subtype.val h).symm (hn j)
    · exact absurd (congrArg Subtype.val h) (hn i)
    · exact congrArg some (hd (congrArg Subtype.val h))
  have hcard : 2 ^ n < 2 ^ Module.finrank (ZMod 2) S := by
    have h := Nat.card_le_card_of_injective e he
    rw [Nat.card_eq_fintype_card, Fintype.card_option, hI,
      Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod] at h
    exact h
  have hr : n + 1 ≤ Module.finrank (ZMod 2) S :=
    (Nat.pow_lt_pow_iff_right (by decide)).mp hcard
  let b := Module.finBasis (ZMod 2) S
  have hb : LinearIndependent (ZMod 2) (b ∘ Fin.castLE hr) :=
    b.linearIndependent.comp _ (Fin.castLE_injective hr)
  exact ⟨S.subtype ∘ₗ Fintype.linearCombination (ZMod 2) (b ∘ Fin.castLE hr),
    S.injective_subtype.comp
      (linearIndependent_iff_injective_fintypeLinearCombination.mp hb)⟩

theorem force_cube {I G : Type} [Fintype I] [AddCommGroup G] {n : ℕ}
    (hI : Fintype.card I = 2 ^ n) (d : I → G) (hd : Function.Injective d)
    (hn : ∀ i, d i ≠ 0) (h2 : ∀ i, d i + d i = 0) :
    ∃ f : (Fin (n+1) → ZMod 2) →+ G, Function.Injective f := by
  let modT : Module (ZMod 2) (twoTorsion G) :=
    AddCommGroup.zmodModule fun x => Subtype.ext ((two_nsmul (x : G)).trans x.2)
  obtain ⟨f, hf⟩ := cube_of_module hI (fun i => (⟨d i, h2 i⟩ : twoTorsion G))
    (fun _ _ h => hd (congrArg Subtype.val h)) (fun i h => hn i (congrArg Subtype.val h))
  exact ⟨(twoTorsion G).subtype.comp f.toAddMonoidHom, Subtype.val_injective.comp hf⟩

end TwinTrade

#print axioms TwinTrade.force_cube
