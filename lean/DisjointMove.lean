import DisjointBasic
import Mathlib.Data.Finset.Prod

/-! A translate avoiding a small forbidden set. -/
namespace DisjointFactors
open Finset

private theorem avoid_image {G : Type*} [Fintype G] (s u : Finset G)
    (h : s.card * u.card < Fintype.card G)
    (move recover : G → G → G) (hinj : ∀ v, Function.Injective (move v))
    (hrec : ∀ v x, recover x (move v x) = v) :
    ∃ (v : G) (t : Finset G), t.card = s.card ∧ Disjoint t u ∧
      ∀ x ∈ s, move v x ∈ t := by
  classical
  let forbidden := (s ×ˢ u).image (fun p => recover p.1 p.2)
  have hsmall : forbidden.card < Fintype.card G := by
    apply lt_of_le_of_lt card_image_le
    rw [card_product]
    exact h
  have hex : ∃ v, v ∉ forbidden := by
    by_contra hnone
    have hsub : (univ : Finset G) ⊆ forbidden := by
      intro v _
      by_contra hv
      exact hnone ⟨v, hv⟩
    exact (not_le.mpr hsmall) (card_le_card hsub)
  obtain ⟨v, hv⟩ := hex
  refine ⟨v, s.image (move v), card_image_of_injective _ (hinj v), ?_,
    fun x hx => mem_image_of_mem _ hx⟩
  apply disjoint_left.mpr
  intro y hy hu
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  exact hv (mem_image.mpr ⟨(x, move v x), mk_mem_product hx hu, hrec v x⟩)

theorem avoid_right {G : Type*} [Group G] [Fintype G] (s u : Finset G) (g : G)
    (h : s.card * u.card < Fintype.card G) :
    ∃ (v : G) (t : Finset G), t.card = s.card ∧ Disjoint t u ∧
      ∀ x ∈ s, g*x*v ∈ t := by
  apply avoid_image s u h (fun v x => g*x*v) (fun x y => (g*x)⁻¹*y)
  · intro v x y he
    exact mul_left_cancel (mul_right_cancel he)
  · intro v x
    exact inv_mul_cancel_left (g*x) v

end DisjointFactors
