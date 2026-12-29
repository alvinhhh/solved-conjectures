import LaminarModel

namespace LaminarConsistency
open Finset
open scoped Classical

private theorem candidate_card : Fintype.card Candidate = 66 := by
  decide

theorem force_row {i j : Fin 5} (m : Schedule i j) (s a b : Bool) (r : Fin 935)
    (W : Finset Candidate) (hw : W.card = 65)
    (ha : W ⊆ active approval (row m s a b r)) :
    W = omitPair s (if s then b else a) := by
  apply eq_of_subset_of_card_le
  · intro c hc
    refine mem_erase.mpr ⟨?_, mem_univ c⟩
    rintro rfl
    obtain ⟨v, hv, h⟩ := mem_biUnion.mp (ha hc)
    have hp := (mem_filter.mp hv).2
    cases v with
    | core t =>
      simp [approval, block, pair] at h
      have ht : s = t := h.elim And.left And.left
      subst t
      simp [row] at hp
    | linked t x f =>
      simp [approval, block] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [row] at hp
    | outer | singleD | singleF => simp [approval, block] at h
  · rw [omitPair, card_erase_of_mem (mem_univ _), card_univ, candidate_card, hw]

theorem different_omissions (a b : Bool) : omitPair false a ≠ omitPair true b := by
  intro he
  have h : Candidate.pair false a ∈ omitPair true b := by simp [omitPair]
  rw [← he] at h
  exact notMem_erase _ _ h


end LaminarConsistency
