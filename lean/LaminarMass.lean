import LaminarPieces

namespace LaminarConsistency
open Finset
open scoped Classical

private theorem other_side (t s : Bool) : t = (!s) ↔ t ≠ s := by
  cases t <;> cases s <;> decide

private theorem outer_mass (s t : Bool) (i : Fin 5) (d : Fin 19) :
    mass (start s i) (.outer t d) =
      if t = s then (if d = designated i then 294525 else 0)
      else (if d = designated i then 0 else 58905) := by
  have hd : i.val = d.val ↔ d = designated i := by
    rw [Fin.ext_iff]
    exact eq_comm
  simp only [mass, start, hd]
  split_ifs
  · change ((univ : Finset (Fin 5)) ×ˢ range 58905).card = 294525
    rw [card_product, card_range, card_univ, Fintype.card_fin]
  · exact card_empty
  · exact card_empty
  · change (({i} : Finset (Fin 5)) ×ˢ range 58905).card = 58905
    rw [card_product, card_range, card_singleton, one_mul]

theorem start_rows (s : Bool) (i : Fin 5) :
    mass (start s i) =
      (startPart s {designated i} 294525 294525 +
        startPart (!s) ({designated i}ᶜ) 117810 58905) +
      rowsOf univ Ballot.singleF 32725 := by
  funext x
  cases x with
  | core t =>
    change (({i} : Finset (Fin 5)) ×ˢ range (if t = s then 294525 else 117810)).card = _
    rw [card_product, card_singleton, card_range, one_mul]
    by_cases h : t = s <;> simp [startPart, rowsOf, sum_apply, unitRow, other_side, h]
  | outer t d =>
    rw [outer_mass]
    by_cases h : t = s <;> by_cases hd : d = designated i <;>
      simp [startPart, rowsOf, sum_apply, unitRow, other_side, h, hd]
  | singleF f =>
    change (({i} : Finset (Fin 5)) ×ˢ range 32725).card = _
    rw [card_product, card_singleton, card_range, one_mul]
    simp [startPart, rowsOf, sum_apply, unitRow]
  | linked _ _ _ | singleD _ => simp [mass, start, startPart, rowsOf, sum_apply, unitRow]

theorem aux_rows {i j : Fin 5} (m : Schedule i j) (s a b : Bool) (r : Fin 935) :
    let L := univ.filter fun f => r ∈ m.low f
    let K := univ.filter fun d => r ∈ m.u d
    let J := univ.filter fun d => r ∈ m.v d
    row m s a b r =
      (leftPart s (chosen s a b) Lᶜ K + rightPart (!s) (chosen (!s) a b) L J) +
      rowsOf (K ∪ J)ᶜ Ballot.singleD 105 := by
  dsimp only
  funext x
  cases x with
  | core t | outer t d =>
    by_cases h : t = s <;> simp [row, leftPart, rightPart, rowsOf, sum_apply, unitRow, other_side, h]
  | linked t c f =>
    by_cases h : t = s
    · subst t
      by_cases hc : c = (if s then b else a) <;>
        simp [row, leftPart, rightPart, rowsOf, sum_apply, unitRow, chosen, other_side, hc]
    · have ht := (other_side t s).mpr h
      rw [ht]
      by_cases hc : c = (if s = false then b else a) <;>
        simp [row, leftPart, rightPart, rowsOf, sum_apply, unitRow, chosen, other_side, hc]
  | singleD d =>
    by_cases hu : r ∈ m.u d <;> by_cases hv : r ∈ m.v d <;>
      simp [row, leftPart, rightPart, rowsOf, sum_apply, unitRow, hu, hv]
  | singleF _ => simp [row, leftPart, rightPart, rowsOf, sum_apply, unitRow]

end LaminarConsistency
