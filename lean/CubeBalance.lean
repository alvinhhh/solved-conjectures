import CubeCover

namespace CubeLayer
open Finset
open scoped Classical

variable {n : ℕ} {C : Type} {R : LayerMarks n C}

/-- The marked set and its antipodal copy cover the layer except for empty
pairs, and overlap precisely on double pairs. -/
private theorem pair_counts {i : Fin n} {b : Bool}
    (h : 2 * ((OnLayer i b).filter (fun x => i ∈ marked R x)).card = (OnLayer i b).card) :
    ((OnLayer i b).filter (Double R i)).card =
      ((OnLayer i b).filter (EmptyPair R i)).card := by
  let A := (OnLayer i b).filter fun x => i ∈ marked R x
  let B := (OnLayer i b).filter fun x => i ∈ marked R (antipode x i)
  have inv (x : Vertex n) : antipode (antipode x i) i = x := partner_involution x i none
  have hab : A.card = B.card := by
    apply card_bij' (fun x _ => antipode x i) (fun x _ => antipode x i)
    · intro x hx
      simpa only [A, B, mem_filter, OnLayer, inv, mem_univ, true_and,
        show antipode x i i = x i from partner_fixed x i none] using hx
    · intro x hx
      simpa only [A, B, mem_filter, OnLayer, mem_univ, true_and,
        show antipode x i i = x i from partner_fixed x i none] using hx
    · exact fun x _ => inv x
    · exact fun x _ => inv x
  have hd : (OnLayer i b).filter (Double R i) = A ∩ B := by
    ext x
    simp only [A, B, mem_filter, mem_inter, Double]
    tauto
  have he : (OnLayer i b).filter (EmptyPair R i) = OnLayer i b \ (A ∪ B) := by
    ext x
    simp only [A, B, mem_filter, mem_sdiff, mem_union, EmptyPair]
    tauto
  have sub : A ∪ B ⊆ OnLayer i b := union_subset (filter_subset _ _) (filter_subset _ _)
  rw [hd, he, card_sdiff_of_subset sub]
  have := card_union_add_card_inter A B
  change 2 * A.card = _ at h
  omega

/-- Each transverse flip injects the double pairs into the empty pairs.
Equal counts make this map surjective. -/
theorem balance_pairs {i : Fin n} {b : Bool}
    (h : 2 * ((OnLayer i b).filter (fun x => i ∈ marked R x)).card = (OnLayer i b).card)
    (hf : ∀ x : Vertex n, x i = b → Double R i x → ∀ k, k ≠ i → EmptyPair R i (flip x k)) :
    ∀ x : Vertex n, x i = b → EmptyPair R i x → ∀ k, k ≠ i → Double R i (flip x k) := by
  intro x hx he k hk
  let D := (OnLayer i b).filter (Double R i)
  let U := (OnLayer i b).filter (EmptyPair R i)
  have hinj : Function.Injective (fun y : Vertex n => flip y k) :=
    Function.Involutive.injective (fun y => flip_twice y k)
  have sub : D.image (fun y => flip y k) ⊆ U := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨hyl, hyd⟩ := mem_filter.mp hy
    have hyi := (mem_filter.mp hyl).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (flip_other y hk.symm).trans hyi⟩,
      hf y hyi hyd k hk⟩
  have eq : D.image (fun y => flip y k) = U := by
    apply eq_of_subset_of_card_le sub
    rw [card_image_of_injective _ hinj]
    exact (pair_counts h).ge
  have hxu : x ∈ U := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx⟩, he⟩
  rw [← eq] at hxu
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hxu
  rw [flip_twice]
  exact (mem_filter.mp hy).2

theorem no_double_single {i : Fin n} {b : Bool} (hn : 5 ≤ n)
    (h : ∀ x : Vertex n, x i = b → ¬Double R i x)
    (hb : ∀ x : Vertex n, x i = b → EmptyPair R i x → ∀ k, k ≠ i → Double R i (flip x k)) :
    SingleLayer R i b := by
  obtain ⟨k, hk, _⟩ := outside_four hn i i i i
  intro x hx
  constructor
  · exact fun ha hm => h x hx ⟨hm, ha⟩
  · intro hm
    by_contra ha
    exact h _ ((flip_other x hk.symm).trans hx) (hb x hx ⟨hm, ha⟩ k hk)

end CubeLayer
