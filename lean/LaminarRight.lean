import LaminarPieces
import LaminarJoin
import LaminarAdd

namespace LaminarConsistency
open Finset
open scoped Classical

theorem rightTree (s t : Bool) (L : Finset (Fin 11)) (K : Finset (Fin 19))
    (hl : L.card = 4) (hk : K.card = 2) :
    Part approval (rightPart s t L K) 24 2520 (occupied s L K) := by
  let leaves : Ballot → Finset Candidate
    | .core _ => {.pair s (!t)}
    | .linked _ _ i => {.small i}
    | _ => ∅
  let branches : Ballot → Finset Candidate
    | .outer _ i => {.outer i}
    | b => insert (.pair s t) (leaves b)
  have hp : pair s = insert (.pair s t) {.pair s (!t)} := by
    ext c
    simp only [pair, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      cases t <;> cases a <;> simp
    · rintro (rfl | rfl)
      · exact ⟨t, rfl⟩
      · exact ⟨!t, rfl⟩
  have pos_add (a b : ℕ) : 0 < a + b ↔ 0 < a ∨ 0 < b := by omega
  have core_eq (b : Ballot) (h : 0 < unitRow (.core s) 378 b) : b = .core s := by
    by_contra hn
    simp [unitRow, hn] at h
  have reverse_or (a b c : Prop) : a ∨ b ∨ c ↔ c ∨ b ∨ a := by
    rw [← or_assoc, or_comm, (show a ∨ b ↔ b ∨ a from or_comm)]
  have core := unitPart (A := leaves) (.core s) (D := {.pair s (!t)})
    (k := 1) (n := 378) rfl (by decide) (by decide) (by simp)
  have linked := manyPart (A := leaves) L (.linked s t) Candidate.small (n := 378)
    (by decide) (by omega) (fun _ _ h => Candidate.small.inj h) (fun _ _ => rfl)
  rw [hl] at linked
  have lower := core.combine linked (by simp [mem_image]) (by decide)
  have inner := lower.addOne (A' := branches) (.pair s t) (by simp [mem_image]) (by
    intro b hb
    rw [Pi.add_apply, pos_add] at hb
    rcases hb with hb | hb
    · obtain rfl := core_eq b hb
      rfl
    · obtain ⟨i, _, rfl⟩ := rowsOf_pos hb
      rfl)
  have outer := manyPart (A := branches) K (.outer s) Candidate.outer (n := 315)
    (by decide) (by omega) (fun _ _ h => Candidate.outer.inj h) (fun _ _ => rfl)
  rw [hk] at outer
  have joined := inner.toPart.combine outer (by
    simp [disjoint_left, mem_image]) (by decide)
  have tree := joined.addAll (A' := approval) (block s) (by
    simp [block, disjoint_left, mem_image]) (by
    intro b hb
    simp only [Pi.add_apply, pos_add] at hb
    rcases hb with (hb | hb) | hb
    · obtain rfl := core_eq b hb
      simp [approval, hp, branches, leaves]
    · obtain ⟨i, _, rfl⟩ := rowsOf_pos hb
      ext c
      simp only [approval, branches, leaves, mem_insert, mem_union, mem_singleton]
      exact reverse_or _ _ _
    · obtain ⟨i, _, rfl⟩ := rowsOf_pos hb
      ext c
      simp only [approval, branches, mem_insert, mem_union, mem_singleton, or_comm])
  rw [blockSize] at tree
  apply tree.toPart.enlarge
  intro c hc
  simp only [occupied, ground, hp, mem_union, mem_insert, mem_singleton] at hc ⊢
  rcases hc with h | ((h | h | h) | h)
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl (Or.inl h)))
  · exact Or.inl (Or.inr (Or.inl (Or.inr h)))
  · exact Or.inr h
  · exact Or.inl (Or.inr (Or.inr h))

end LaminarConsistency
