import LaminarPieces
import LaminarJoin

/-! The two large branches and the final singletons have disjoint supports. -/

noncomputable section
namespace LaminarConsistency
open Finset
open scoped Classical

variable {K J : Finset (Fin 19)} {L : Finset (Fin 11)}

theorem oppositeGround (s : Bool) (hd : Disjoint K J) :
    Disjoint (ground s K) (ground (!s) J) := by
  apply disjoint_left.mpr
  intro c h g
  cases c with
  | block t i | pair t i =>
    cases s <;> cases t <;> simp [ground, block, pair] at h g
  | small => simp [ground, block, pair] at h
  | outer d =>
    simp [ground, block, pair] at h g
    exact disjoint_left.mp hd h g

theorem oppositeOccupied (s : Bool) (hd : Disjoint K J) :
    Disjoint (occupied s Lᶜ K) (occupied (!s) L J) := by
  apply disjoint_left.mpr
  intro c h g
  rcases mem_union.mp h with x | x
  · rcases mem_union.mp g with y | y
    · exact disjoint_left.mp (oppositeGround s hd) x y
    · obtain ⟨f, _, rfl⟩ := mem_image.mp y
      simp [ground, block, pair] at x
  · obtain ⟨f, hf, rfl⟩ := mem_image.mp x
    simp [occupied, ground, block, pair] at g
    exact mem_compl.mp hf g

theorem joinStart (s : Bool) (d : Fin 19)
    (x : Part approval (startPart s {d} 294525 294525) 18 589050 (ground s {d}))
    (y : Part approval (startPart (!s) {d}ᶜ 117810 58905) 36 1178100 (ground (!s) {d}ᶜ)) :
    let p := (startPart s {d} 294525 294525 + startPart (!s) {d}ᶜ 117810 58905) +
      rowsOf univ Ballot.singleF 32725
    Laminar approval p 65 ∧ pop p = 2127125 := by
  have h := x.combine y (oppositeGround s disjoint_compl_right) (by decide)
  have single := manyPart (A := approval) univ Ballot.singleF Candidate.small
    (n := 32725) (by decide) (by simp) (fun _ _ e => Candidate.small.inj e) (by intros; rfl)
  rw [card_univ, Fintype.card_fin] at single
  have total := h.toPart.combine single (by
    apply disjoint_left.mpr
    intro c hc hs
    obtain ⟨f, _, rfl⟩ := mem_image.mp hs
    simp [ground, block, pair] at hc) (by decide)
  exact ⟨total.feasible, total.voters⟩

theorem joinAux (s t u : Bool) (hd : Disjoint K J) (hk : K.card = 12) (hj : J.card = 2)
    (x : Part approval (leftPart s t Lᶜ K) 36 3780 (occupied s Lᶜ K))
    (y : Part approval (rightPart (!s) u L J) 24 2520 (occupied (!s) L J)) :
    Laminar approval ((leftPart s t Lᶜ K + rightPart (!s) u L J) +
      rowsOf (K ∪ J)ᶜ Ballot.singleD 105) 65 := by
  have h := x.combine y (oppositeOccupied s hd) (by decide)
  have hcard : (K ∪ J)ᶜ.card = 5 := by
    rw [card_compl, Fintype.card_fin, card_union_of_disjoint hd, hk, hj]
  have single := manyPart (A := approval) (K ∪ J)ᶜ Ballot.singleD Candidate.outer
    (n := 105) (by decide) (by omega) (fun _ _ e => Candidate.outer.inj e) (by intros; rfl)
  rw [hcard] at single
  have total := h.toPart.combine single (by
    apply disjoint_left.mpr
    intro c hc hs
    obtain ⟨d, hd', rfl⟩ := mem_image.mp hs
    simp [occupied, ground, block, pair] at hc
    exact mem_compl.mp hd' (mem_union.mpr hc)) (by decide)
  exact total.feasible

end LaminarConsistency
end
