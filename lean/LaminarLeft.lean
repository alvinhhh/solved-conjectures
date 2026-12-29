import LaminarPieces
import LaminarJoin
import LaminarAdd

namespace LaminarConsistency
open Finset
open scoped Classical

set_option maxHeartbeats 600000 in
theorem leftTree (s t : Bool) (L : Finset (Fin 11)) (K : Finset (Fin 19))
    (hl : L.card = 7) (hk : K.card = 12) :
    Part approval (leftPart s t L K) 36 3780 (occupied s L K) := by
  let leaves : Ballot → Finset Candidate
    | .linked _ _ i => {.small i}
    | .outer _ i => {.outer i}
    | _ => ∅
  let branches : Ballot → Finset Candidate
    | .linked _ _ i => {.pair s t, .small i}
    | b => leaves b
  have small := manySplit (A := leaves) L (.linked s t) Candidate.small
    (n := 216) (by decide) (by omega) (by intro i j h; exact Candidate.small.inj h)
    (by intros; rfl)
  have linked := small.addOne (A' := branches) (.pair s t) (by simp) (by
    intro b hb
    obtain ⟨i, _, rfl⟩ := rowsOf_pos hb
    rfl)
  have outer := manyPart (A := branches) K (.outer s) Candidate.outer
    (n := 189) (by decide) (by omega) (by intro i j h; exact Candidate.outer.inj h)
    (by intros; rfl)
  rw [hl] at linked
  rw [hk] at outer
  have joined := linked.toPart.combine outer (by
    rw [disjoint_left]
    intro c hc ho
    obtain ⟨i, _, rfl⟩ := mem_image.mp ho
    simp at hc) (by decide)
  have tree := joined.addAll (A' := approval) (block s) (by
    rw [disjoint_left]
    intro c hc
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    simp) (by
    intro b hb
    rw [Pi.add_apply] at hb
    rcases Nat.add_pos_iff_pos_or_pos.mp hb with h | h
    · obtain ⟨i, _, rfl⟩ := rowsOf_pos h
      ext c
      simp [approval, branches, or_comm, or_left_comm, or_assoc]
    · obtain ⟨i, _, rfl⟩ := rowsOf_pos h
      ext c
      simp [approval, branches, leaves, or_comm])
  rw [blockSize] at tree
  apply tree.toPart.enlarge
  intro c hc
  have ht : Candidate.pair s t ∈ pair s := mem_image_of_mem _ (mem_univ t)
  simp only [mem_union, mem_insert] at hc
  simp only [occupied, ground, mem_union]
  rcases hc with h | ((rfl | h) | h)
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl ht))
  · exact Or.inr h
  · exact Or.inl (Or.inr (Or.inr h))


end LaminarConsistency
