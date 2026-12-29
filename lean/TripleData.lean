import BobCompare
import PoolSavings
import Mathlib.Data.Multiset.Filter

set_option autoImplicit false
set_option warningAsError true

namespace TripleGame
open BobGame

/-- Unopened parts, with the singletons kept apart from the larger parts. -/
def board (a : ℕ) (M : Parts) : Parts := Multiset.replicate a 1 + M

def Bulk (M : Parts) : Prop := ∀ r ∈ M, 3 ≤ r

def tall (M : Parts) : ℕ := M.countP (fun r => 4 ≤ r)

/-- Total amount by which the sizes exceed a cut at height t. -/
def spill (t : ℕ) (M : Parts) : ℕ := (M.map (fun r => r - t)).sum

theorem board_card (a : ℕ) (M : Parts) : (board a M).card = a + M.card := by
  simp [board]

theorem board_good (a : ℕ) {M : Parts} (hm : Bulk M) : Good (board a M) := by
  intro r hr
  rw [board, Multiset.mem_add, Multiset.mem_replicate] at hr
  rcases hr with ⟨_, rfl⟩ | h
  · omega
  · have := hm r h
    omega

theorem board_top (a t : ℕ) {M : Parts} (ht : 1 ≤ t) (hb : Bounded t M) :
    Bounded t (board a M) := by
  intro r hr
  rw [board, Multiset.mem_add, Multiset.mem_replicate] at hr
  rcases hr with ⟨_, rfl⟩ | h
  · exact ht
  · exact hb r h

theorem board_cons (a t : ℕ) (M : Parts) :
    board a (t ::ₘ M) = t ::ₘ board a M := by
  rw [board, board, Multiset.add_cons]

theorem board_join (a b : ℕ) (M N : Parts) :
    board (a+b) (M+N) = board a M + board b N := by
  simp only [board, Multiset.replicate_add]
  ac_rfl

theorem tall_cons (r : ℕ) (M : Parts) :
    tall (r ::ₘ M) = tall M + if 4 ≤ r then 1 else 0 := by
  simp only [tall, Multiset.countP_cons]

theorem tall_add (M N : Parts) : tall (M+N) = tall M + tall N := by
  simp [tall]

theorem tall_le (M : Parts) : tall M ≤ M.card := Multiset.countP_le_card _ _

theorem tall_triple {M : Parts} (h : 3 ∈ M) : tall M < M.card := by
  have e := Multiset.cons_erase h
  have b := tall_le (M.erase 3)
  have d := tall_cons 3 (M.erase 3)
  rw [e, ite_eq_right (by decide : ¬ 4 ≤ 3)] at d
  have c := Multiset.card_cons 3 (M.erase 3)
  rw [e] at c
  omega

theorem spill_cons (t r : ℕ) (M : Parts) :
    spill t (r ::ₘ M) = r - t + spill t M := by
  simp [spill]

theorem spill_add (t : ℕ) (M N : Parts) : spill t (M+N) = spill t M + spill t N := by
  simp [spill]

theorem spill_zero {t : ℕ} {M : Parts} (hb : Bounded t M) : spill t M = 0 := by
  induction M using Multiset.induction_on with
  | empty => rfl
  | @cons r M ih =>
    have hr := hb r (Multiset.mem_cons_self _ _)
    rw [spill_cons, ih (fun u h => hb u (Multiset.mem_cons_of_mem h))]
    omega

theorem split_cost (Q : List ℕ) (e : ℕ) :
    (delta Q e).sum = (Q.sum : ℤ) - 2 * Q.length - 2 * (e : ℤ) := by
  induction Q with
  | nil =>
    change (List.replicate e (-2 : ℤ)).sum = (0 : ℤ) - 2 * 0 - 2 * (e : ℤ)
    induction e with
    | zero => rfl
    | succ e ih =>
      rw [List.replicate_succ, List.sum_cons]
      omega
  | cons r Q ih =>
    change (((r : ℤ) - 2) :: delta Q e).sum = _
    rw [List.sum_cons, List.sum_cons, List.length_cons, ih]
    omega

theorem ones_sum (a : ℕ) : (List.replicate a 1 : List ℕ).sum = a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [List.replicate_succ, List.sum_cons, ih, Nat.add_comm]

end TripleGame
