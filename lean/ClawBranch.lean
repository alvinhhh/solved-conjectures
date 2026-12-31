import ClawFlag

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section
namespace ClawStars
open Finset
open scoped Classical

variable {V : Type*} {K : Family V} {s B U : Finset V} {v : V} {d : ℕ}

theorem branches (v : V) (B U : Finset V) :
    B ∪ U ⊆ insert v (B.erase v ∪ U) := by
  intro a ha
  rcases mem_union.mp ha with h|h
  · rcases mem_insert.mp (insert_erase_subset v B h) with h|h
    · exact mem_insert.mpr (Or.inl h)
    exact mem_insert_of_mem (mem_union_left _ h)
  exact mem_insert_of_mem (mem_union_right _ h)

theorem Cover.takeOne (cap : Cover K s (B ∪ U)) (v : V) :
    Cover K (insert v s) (B.erase v ∪ U) := by
  intro X hx sub a ha
  rcases mem_union.mp (cap _ hx ((subset_insert v s).trans sub) ha) with h|h
  · exact mem_union_left _ (mem_insert_of_mem h)
  rcases mem_insert.mp (branches v B U h) with h|h
  · exact mem_union_left _ (mem_insert.mpr (Or.inl h))
  exact mem_union_right _ h

theorem Narrow.takeOne (p : Narrow K s B) (v : V) :
    Narrow K (insert v s) (B.erase v) := by
  apply p.take
  intro a ha
  rcases mem_union.mp ha with h|h
  · exact mem_union_left _ (mem_insert_of_mem h)
  rcases mem_insert.mp (insert_erase_subset v B h) with h|h
  · exact mem_union_left _ (mem_insert.mpr (Or.inl h))
  exact mem_union_right _ h

theorem peel_bound (closed : DownClosed K) (cap : Cover K s (B ∪ U))
    (p : Narrow K s B) (cost : 2 * #s + 2 * #B + #U ≤ 2 * d + 1) :
    Peel K s d := by
  induction B using Finset.strongInductionOn generalizing K s with
  | _ B ih =>
    rcases eq_empty_or_nonempty B with rfl|⟨v,hv⟩
    · rw [empty_union] at cap
      rw [card_empty] at cost
      exact peel_flag closed cap p (by omega)
    have cc := card_erase_add_one hv
    have si := card_insert_le v s
    apply peel_split (v:=v)
    · exact ih _ (erase_ssubset hv) closed (cap.takeOne v) (p.takeOne v) (by omega)
    exact ih _ (erase_ssubset hv) (closed.remove _) (cap.skip (branches v B U))
      (p.skip (insert_erase_subset v B)) (by omega)

end ClawStars
end
