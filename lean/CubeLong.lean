import CubeCover

namespace CubeLayer

open Finset

variable {n r : ℕ}

/-- Within a layer, a long edge can fix at most one further coordinate. -/
theorem long_edge (hn : n = r + 3) {i : Fin n} {x y : Vertex n}
    (hi : y i = x i) (he : r < hamming x y) :
    y = antipode x i ∨ ∃ k, k ≠ i ∧ y = mate x i k := by
  have opposite : ∀ a b : Bool, a ≠ b → a = !b := by decide
  by_cases hk : ∃ k, k ≠ i ∧ y k = x k
  · obtain ⟨k, hki, hk⟩ := hk
    refine Or.inr ⟨k, hki, ?_⟩
    -- The differing coordinates exhaust the free coordinates of this face.
    have diff : (univ.filter fun j => x j ≠ y j) = univ \ {i, k} := by
      apply eq_of_subset_of_card_le
      · intro j hj
        have hne := (mem_filter.mp hj).2
        refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
        rw [mem_insert, mem_singleton]
        rintro (rfl | rfl)
        · exact hne hi.symm
        · exact hne hk.symm
      · rw [card_sdiff_of_subset (subset_univ _), card_pair hki.symm, card_univ,
            Fintype.card_fin]
        unfold hamming at he
        omega
    funext j
    unfold mate
    split
    · next h => rcases h with rfl | rfl <;> assumption
    · next h =>
        have hj : j ∈ (univ : Finset (Fin n)) \ {i, k} := by simpa using h
        rw [← diff] at hj
        exact opposite _ _ (mem_filter.mp hj).2.symm
  · left
    funext j
    unfold antipode
    split
    · next h => exact h ▸ hi
    · next h => exact opposite _ _ fun heq => hk ⟨j, h, heq⟩

/-- Two edges of a co-chordal graph have a cross edge. -/
theorem cross_edge {α : Type} {F : α → α → Prop} (hs : ∀ x y, F x y → F y x)
    (hc : CoChordal F) {a b c d : α} (h : F a b) (h' : F c d) :
    F a c ∨ F a d ∨ F b c ∨ F b d := by
  obtain ⟨rank, inj, elim⟩ := hc
  -- A vertex missing both endpoints must follow one of them in the order.
  have earlier (u v w : α) (e : F v w) (hv : ¬F u v) (hw : ¬F u w) :
      min (rank v) (rank w) < rank u := by
    by_contra! hle
    obtain ⟨huv, huw⟩ := le_min_iff.mp hle
    have nv : u ≠ v := fun heq => hw (heq.symm ▸ e)
    have nw : u ≠ w := fun heq => hv (heq.symm ▸ hs _ _ e)
    exact elim u v w (lt_of_le_of_ne huv (inj.ne nv)) (lt_of_le_of_ne huw (inj.ne nw)) hv hw e
  by_contra hnone
  simp only [not_or] at hnone
  obtain ⟨hac, had, hbc, hbd⟩ := hnone
  have h₁ := lt_min (earlier a c d h' hac had) (earlier b c d h' hbc hbd)
  have h₂ := lt_min (earlier c a b h (mt (hs _ _) hac) (mt (hs _ _) hbc))
    (earlier d a b h (mt (hs _ _) had) (mt (hs _ _) hbd))
  exact lt_asymm h₁ h₂

end CubeLayer
