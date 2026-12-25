import BobSchedule
import BobTransfer
import BobSmall

/-!
For a list of changes counted with prospective replies, move a sublist
across the intervention at an empty pool. Each output list records a
legal order of play and the final balance.
-/

namespace BobExchange

open BobSchedule

/-- The first schedule ends with Bob to move at zero. After his opening
of size a, the second schedule returns the pool to b - 1. The total
number of replies is unchanged. Availability of parts to open and a
nonempty reserve throughout the two schedules are handled in the proof. -/
theorem transfer_schedule (a b : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (xs ys : List ℤ) (hx : ∀ d ∈ xs, -2 ≤ d) (hy : ∀ d ∈ ys, -2 ≤ d)
    (hbalance : a + (xs ++ ys).sum = 0) (htransfer : ys.sum = b - a) :
    ∃ us vs, xs.Perm us ∧ ys.Perm vs ∧
      Plays (b - 1) us (-1) ∧ Plays (a - 1) vs (b - 1) ∧
      0 < us.length ∧ us.length - 1 + vs.length = (xs ++ ys).length - 1 := by
  rw [List.sum_append] at hbalance
  obtain ⟨us, hu, hr⟩ := schedule (b - 1) (-1) xs hx (by omega) (by omega) (by omega)
  obtain ⟨vs, hv, hs⟩ := schedule (a - 1) (b - 1) ys hy (by omega) (by omega) (by omega)
  have hn : xs ≠ [] := by
    intro hz
    rw [hz, List.sum_nil] at hbalance
    omega
  have hlen := List.length_pos_of_ne_nil hn
  refine ⟨us, vs, hu, hv, hr, hs, ?_, ?_⟩
  · exact hu.length_eq ▸ hlen
  · rw [List.length_append, ← hu.length_eq, ← hv.length_eq]
    omega

/-- Even sizes can be opened with paired pool moves without changing
the starting balance. The empty list is permitted. -/
theorem preserve_pool (p : ℤ) (hp : 0 ≤ p) (xs : List ℤ)
    (hx : ∀ d ∈ xs, -2 ≤ d) (hs : xs.sum = 0) :
    ∃ us, xs.Perm us ∧ Plays p us p :=
  schedule p p xs hx hp (by omega) (by omega)

end BobExchange

#print axioms BobExchange.transfer_schedule
#print axioms BobExchange.preserve_pool
