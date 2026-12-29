import LaminarPieces
import LaminarJoin
import LaminarAdd

namespace LaminarConsistency
open Finset
open scoped Classical

theorem starter (s : Bool) (K : Finset (Fin 19)) (w u v : ℕ)
    (hw : 0 < w) (hw' : w ≤ 2) (hk : 0 < K.card) (hu : 0 < u) (hv : 0 < v)
    (hb : u = w * v) :
    Part approval (startPart s K u v) (w + K.card + 16) (u + K.card * v) (ground s K) := by
  let reduced : Ballot → Finset Candidate
    | .core t => pair t
    | .outer _ i => {.outer i}
    | _ => ∅
  have core := unitPart (A := reduced) (.core s) (D := pair s) rfl hw hu
    (by rwa [pairSize])
  have leaves := manyPart (A := reduced) K (.outer s) Candidate.outer hv hk
    (fun _ _ h => Candidate.outer.inj h) (fun _ _ => rfl)
  have separate : Disjoint (pair s) (K.image Candidate.outer) := by
    apply disjoint_left.mpr
    intro c hc
    obtain ⟨a, _, rfl⟩ := mem_image.mp hc
    simp
  have joined := core.combine leaves separate (by rw [hb]; ac_rfl)
  have fresh : Disjoint (block s) (pair s ∪ K.image Candidate.outer) := by
    apply disjoint_left.mpr
    intro c hc
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    simp [pair]
  have restored := joined.addAll (A' := approval) (block s) fresh (by
    intro b h
    by_cases he : b = .core s
    · subst b
      rfl
    · have ho : 0 < rowsOf K (.outer s) v b := by
        simpa [unitRow, he] using h
      obtain ⟨i, _, rfl⟩ := rowsOf_pos ho
      simp [approval, reduced])
  rw [blockSize] at restored
  exact restored.toPart

end LaminarConsistency
