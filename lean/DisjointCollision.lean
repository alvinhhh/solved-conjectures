import DisjointMove

namespace DisjointFactors
open Finset

theorem collision {G : Type*} [Group G] [Fintype G] (s u : Finset G) (g : G)
    (h : s.card * u.card ≤ Fintype.card G) (a b : G) (ha : a ∈ s) (hb : b ∈ s)
    (hne : a ≠ b) (v : G) (hva : v*a*g ∈ u) (hvb : v*b*g ∈ u) :
    ∃ (w : G) (t : Finset G), t.card = s.card ∧ Disjoint t u ∧
      ∀ x ∈ s, w*x*g ∈ t := by
  classical
  let recover : G × G → G := fun p => p.2 * (p.1 * g)⁻¹
  have hrec (w x : G) : recover (x, w*x*g) = w := by
    change w*x*g * (x*g)⁻¹ = w
    rw [mul_assoc w x g, mul_inv_cancel_right]
  let forbidden := (s ×ˢ u).image recover
  have hlt : forbidden.card < (s ×ˢ u).card := by
    apply lt_of_le_of_ne card_image_le
    intro he
    have hinj : Set.InjOn recover ↑(s ×ˢ u) := card_image_iff.mp he
    have hp : (a, v*a*g) = (b, v*b*g) :=
      hinj (mk_mem_product ha hva) (mk_mem_product hb hvb)
        ((hrec v a).trans (hrec v b).symm)
    exact hne (congrArg Prod.fst hp)
  rw [card_product] at hlt
  have hex : ∃ w, w ∉ forbidden := by
    by_contra hnone
    have hsub : (univ : Finset G) ⊆ forbidden := by
      intro w _
      by_contra hw
      exact hnone ⟨w, hw⟩
    exact (not_le.mpr (lt_of_lt_of_le hlt h)) (card_le_card hsub)
  obtain ⟨w, hw⟩ := hex
  have hinj : Function.Injective (fun x => w*x*g) := by
    intro x y he
    exact mul_left_cancel (mul_right_cancel he)
  refine ⟨w, s.image (fun x => w*x*g), card_image_of_injective _ hinj, ?_,
    fun x hx => mem_image_of_mem _ hx⟩
  apply disjoint_left.mpr
  intro y hy hu
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  exact hw (mem_image.mpr ⟨(x, w*x*g), mk_mem_product hx hu, hrec w x⟩)

end DisjointFactors
