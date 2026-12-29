import CubeCover

namespace CubeLayer

open Finset
open scoped Classical

variable {n : ℕ}

/-- Away from one exceptional direction, near vertices agree everywhere
or disagree everywhere on the free coordinates. -/
private theorem near_uniform {i : Fin n} {y z : Vertex n} (h : Near i y z) :
    ∃ m, ∀ a b : Fin n, a ≠ i → a ≠ m → b ≠ i → b ≠ m →
      (y a = z a ↔ y b = z b) := by
  rcases h with rfl | rfl | ⟨m, _, rfl | rfl⟩
  · exact ⟨i, fun _ _ _ _ _ _ => iff_of_true rfl rfl⟩
  · refine ⟨i, ?_⟩
    intro a b ha _ hb _
    simp [antipode, ha, hb]
  · refine ⟨m, ?_⟩
    intro a b _ ha _ hb
    simp [flip, ha, hb]
  · refine ⟨m, ?_⟩
    intro a b hai ham hbi hbm
    simp [mate, hai, ham, hbi, hbm]

/-- Two different directions would give opposite agreement patterns at
a nonexceptional direction and a coordinate outside all four indices. -/
private theorem same_direction (hn : 5 ≤ n) {i k l : Fin n} {x y z : Vertex n}
    (hki : k ≠ i) (hli : l ≠ i)
    (hy : y = flip x k ∨ y = mate x i k)
    (hz : z = flip x l ∨ z = mate x i l) (h : Near i y z) : k = l := by
  by_contra hkl
  obtain ⟨m, hm⟩ := near_uniform h
  obtain ⟨a, hai, hak, hal, ham⟩ := outside_four hn i k l m
  by_cases hkm : k = m
  · subst m
    have e := hm l a hli (Ne.symm hkl) hai ham
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
      simp [flip, mate, hli, Ne.symm hkl, hai, hak, hal] at e
  · have e := hm k a hki hkm hai ham
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
      simp [flip, mate, hki, hkl, hai, hak, hal] at e

/-- A pairwise near family occupies at most two antipodal pairs. -/
theorem folded_cap (hn : 5 ≤ n) (i : Fin n) (s : Finset (Vertex n))
    (h : ∀ x ∈ s, ∀ y ∈ s, Near i x y) : s.card ≤ 4 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  by_cases hs : s ⊆ {x, antipode x i}
  · exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))
  obtain ⟨y, hy, hny⟩ := not_subset.mp hs
  simp only [mem_insert, mem_singleton, not_or] at hny
  obtain ⟨k, hki, hyk⟩ := ((h x hx y hy).resolve_left hny.1).resolve_left hny.2
  have sub : s ⊆ {x, antipode x i, flip x k, mate x i k} := by
    intro z hz
    simp only [mem_insert, mem_singleton]
    rcases h x hx z hz with e | e | ⟨l, hli, hzl⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · have e := same_direction hn hki hli hyk hzl (h y hy z hz)
      subst l
      exact Or.inr (Or.inr hzl)
  refine (card_le_card sub).trans ?_
  have h₁ := card_insert_le x {antipode x i, flip x k, mate x i k}
  have h₂ := card_insert_le (antipode x i) {flip x k, mate x i k}
  have h₃ := card_insert_le (flip x k) {mate x i k}
  have h₄ := card_singleton (mate x i k)
  omega

end CubeLayer
