import TripleBounds
import BobAnswer

set_option autoImplicit false
set_option warningAsError true

namespace TripleGame
open BobGame
open scoped Classical

theorem numerical (s : Scores) (a : ℕ) (L : List ℕ) (ha : 1 ≤ a)
    (hm : ∀ r ∈ L, 3 ≤ r) (tr : 3 ∈ L) (ord : L.Pairwise (· ≥ ·)) :
    a + L.length + s.A (board a ↑L) 0 = formula a L := by
  have h : Bulk ↑L := fun r hr => hm r (Multiset.mem_coe.mp hr)
  exact le_antisymm (value_upper s a L ha h tr ord) (value_lower s a L ha h tr)

/-- Jayasinghe's Open problem 5.1, with at least one singleton and
at least one triple. The fibre sizes may otherwise be any integers
at least three. Both players have all legal moves at their disposal. -/
theorem palette_threshold {V I : Type} [Fintype V] [Fintype I]
    (π : V → I) (sur : Function.Surjective π)
    (a : ℕ) (L : List ℕ) (ha : 1 ≤ a)
    (hm : ∀ r ∈ L, 3 ≤ r) (tr : 3 ∈ L) (ord : L.Pairwise (· ≥ ·))
    (sizes : Finset.univ.val.map (fun i => (fibre π i).card) = board a ↑L) (k : ℕ) :
    Win π false (Fintype.card V) false none (fun _ => (none : Option (Fin k))) ↔
      k < formula a L := by
  have hc := congrArg Multiset.card sizes
  rw [Multiset.card_map, board_card] at hc
  change Fintype.card I = a + L.length at hc
  rw [initial_value π sur k false, sizes, hc, numerical gameScores a L ha hm tr ord]

end TripleGame
