import SwitchSZ
import SwitchClosed
import SwitchSpan
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.Data.Fintype.EquivFin

noncomputable section
open Classical

namespace RankKernel

variable {F J : Type} [Field F] [Fintype F] [Fintype J]

private theorem check_extend (H : Submodule F (J → F)) (C : Set (J → F))
    (hq : 2 < Fintype.card F)
    (hover : Fintype.card F * Nat.card (↥(C ∩ (H : Set (J → F)))) >
      (Fintype.card F - 2) * Nat.card H)
    (s : Finset J) (f : J → Equiv.Perm F) (c : F)
    (h : ∀ x ∈ C, check s f x = c) :
    ∀ x ∈ H, check s f x = c := by
  let k := Module.finrank F H
  let e : (Fin k → F) ≃ₗ[F] H := (Module.finBasis F H).equivFun.symm
  let L : J → (Fin k → F) →ₗ[F] F :=
    fun i => (LinearMap.proj i).comp (H.subtype.comp e.toLinearMap)
  let S := Finset.univ.filter fun u => (e u : J → F) ∈ C
  let E : ↥(C ∩ (H : Set (J → F))) ≃ ↥S := {
    toFun := fun x => ⟨e.symm ⟨x.val, x.property.2⟩, by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, e.apply_symm_apply]
      exact x.property.1⟩
    invFun := fun u => ⟨e u.val, (Finset.mem_filter.mp u.property).2, (e u.val).property⟩
    left_inv := by intro x; ext1; simp
    right_inv := by intro u; ext1; simp }
  have he : Nat.card H = Fintype.card (Fin k → F) :=
    (Nat.card_congr e.symm.toEquiv).trans Nat.card_eq_fintype_card
  have he' : Nat.card (↥(C ∩ (H : Set (J → F)))) = S.card :=
    (Nat.card_congr E).trans (Nat.card_eq_fintype_card.trans (Fintype.card_coe S))
  rw [he, he'] at hover
  have hall := switch_extend hq L f s c S hover (fun u hu =>
    h _ (Finset.mem_filter.mp hu).2)
  intro x hx
  obtain ⟨u, hu⟩ := e.surjective (⟨x, hx⟩ : H)
  have eq : (e u : J → F) = x := congrArg Subtype.val hu
  rw [← eq]
  exact hall u

/-- A set containing strictly more than (q-2)/q of a linear code of covering radius
at most one cannot lose affine rank under independent symbol or coordinate changes. -/
theorem small_switch_cover (H : Submodule F (J → F)) (C : Set (J → F))
    (hp : CoversOne (H : Set (J → F))) (hq : 2 < Fintype.card F)
    (hover : Fintype.card F * Nat.card (↥(C ∩ (H : Set (J → F)))) >
      (Fintype.card F - 2) * Nat.card H)
    (σ : Equiv.Perm J) (π : J → Equiv.Perm F) :
    Module.finrank F (affineSpan F C).direction ≤
      Module.finrank F (affineSpan F (relabel σ π '' C)).direction := by
  have hc : C.Nonempty := by
    by_contra hem
    simp [Set.not_nonempty_iff_eq_empty.mp hem] at hover
  apply switch_span C hc _ σ π
  intro s f c h
  exact switch_closed_cover H hp s f c (check_extend H C hq hover s f c h)

/-- A set containing strictly more than (q-2)/q of a linear 1-perfect code
cannot lose affine rank under any independent symbol or coordinate changes. -/
theorem small_switch (H : Submodule F (J → F)) (C : Set (J → F))
    (hp : Perfect (H : Set (J → F))) (hq : 2 < Fintype.card F) (hn : 2 ≤ Fintype.card J)
    (hover : Fintype.card F * Nat.card (↥(C ∩ (H : Set (J → F)))) >
      (Fintype.card F - 2) * Nat.card H)
    (σ : Equiv.Perm J) (π : J → Equiv.Perm F) :
    Module.finrank F (affineSpan F C).direction ≤
      Module.finrank F (affineSpan F (relabel σ π '' C)).direction := by
  -- Keep the original named arguments for callers.
  have _ := hn
  exact small_switch_cover H C hp.coversOne hq hover σ π

end RankKernel
