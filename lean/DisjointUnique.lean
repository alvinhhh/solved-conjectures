import DisjointBasic
import Mathlib.Data.Finset.Prod

/-! A covering product of the correct cardinality has unique representations. -/
namespace DisjointFactors
open Finset

private theorem count_choices {G : Type*} (L : List (Finset G)) :
    ∃ T : Finset (List G), T.card = (sizes L).prod ∧
      ∀ xs, xs ∈ T ↔ Chooses L xs := by
  classical
  induction L with
  | nil =>
    refine ⟨{[]}, by simp [sizes], ?_⟩
    intro xs
    rw [mem_singleton]
    constructor
    · rintro rfl
      exact List.Forall₂.nil
    · intro h
      cases h
      rfl
  | cons s L ih =>
    obtain ⟨T, hcard, hmem⟩ := ih
    let prepend : G × List G → List G := fun p => p.1 :: p.2
    have hinj : Function.Injective prepend := by
      rintro ⟨x, xs⟩ ⟨y, ys⟩ h
      exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2
    refine ⟨(s ×ˢ T).image prepend, ?_, ?_⟩
    · rw [card_image_of_injective _ hinj, card_product, hcard]
      simp [sizes]
    · intro zs
      rw [mem_image]
      constructor
      · rintro ⟨⟨x, xs⟩, hm, rfl⟩
        obtain ⟨hx, hxs⟩ := mem_product.mp hm
        exact List.Forall₂.cons hx ((hmem xs).mp hxs)
      · intro h
        cases h with
        | cons hx hxs =>
          exact ⟨(_, _), mk_mem_product hx ((hmem _).mpr hxs), rfl⟩

theorem unique_of_cover {G : Type*} [Group G] [Fintype G] {L : List (Finset G)}
    (hcard : (sizes L).prod = Fintype.card G) (hc : ∀ x, Represents L x) :
    UniqueProducts L := by
  classical
  obtain ⟨T, hsize, hmem⟩ := count_choices L
  have hall : T.image List.prod = (univ : Finset G) := by
    ext x
    obtain ⟨xs, hx, he⟩ := hc x
    exact iff_of_true (mem_image.mpr ⟨xs, (hmem _).mpr hx, he⟩) (mem_univ _)
  have hinj : Set.InjOn List.prod (T : Set (List G)) :=
    card_image_iff.mp (by rw [hall, card_univ, hsize, hcard])
  intro x
  obtain ⟨xs, hx, he⟩ := hc x
  refine ⟨xs, ⟨hx, he⟩, ?_⟩
  rintro ys ⟨hy, hyx⟩
  exact hinj ((hmem _).mpr hy) ((hmem _).mpr hx) (hyx.trans he.symm)

end DisjointFactors
