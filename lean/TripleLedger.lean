import TripleData

set_option autoImplicit false
set_option warningAsError true

namespace TripleGame
open BobGame
open PoolSavings (h hsum oddCount)

/-- A subtotal and its parity correction, before subtracting the singletons. -/
theorem twice_sum (M : Parts) (hm : Bulk M) :
    2 * hsum M + 2 * M.card = M.sum + oddCount M := by
  induction M using Multiset.induction_on with
  | empty => rfl
  | @cons r M ih =>
    have hr := hm r (Multiset.mem_cons_self _ _)
    specialize ih (fun t ht => hm t (Multiset.mem_cons_of_mem ht))
    rw [PoolSavings.hsum_cons, PoolSavings.oddCount_cons, Multiset.card_cons, Multiset.sum_cons]
    unfold h
    omega

theorem sum_join (Y N : Parts) :
    hsum (Y+N) = hsum Y + hsum N ∧ oddCount (Y+N) = oddCount Y + oddCount N := by
  simp [hsum, oddCount]

theorem spill_charge {t : ℕ} {M : Parts} (ht : 2 ≤ t) (hm : Bulk M) :
    spill t M + 2 * M.card ≤ M.sum := by
  induction M using Multiset.induction_on with
  | empty => exact le_rfl
  | @cons r M ih =>
    have hr := hm r (Multiset.mem_cons_self _ _)
    specialize ih (fun u hu => hm u (Multiset.mem_cons_of_mem hu))
    rw [spill_cons, Multiset.card_cons, Multiset.sum_cons]
    omega

theorem threes (M : Parts) (hm : Bulk M) (hb : Bounded 3 M) :
    hsum M = M.card ∧ oddCount M = M.card := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨rfl, rfl⟩
  | @cons r M ih =>
    have hr := hm r (Multiset.mem_cons_self _ _)
    have br := hb r (Multiset.mem_cons_self _ _)
    obtain ⟨e, f⟩ := ih (fun t ht => hm t (Multiset.mem_cons_of_mem ht))
      (fun t ht => hb t (Multiset.mem_cons_of_mem ht))
    rw [show r = 3 by omega, PoolSavings.hsum_cons, PoolSavings.oddCount_cons,
      Multiset.card_cons, e, f]
    unfold h
    omega

/-- At a Bob opening the parity inequality can be carried back through
earlier phases. A completely exhausted nonsingleton pool needs no allowance. -/
def ParityBound (a : ℕ) (M : Parts) (v : ℕ) : Prop :=
  hsum M ≤ v ∨ (hsum M ≤ v + 2 ∧ 2 * hsum M + a ≤ 2 * v + oddCount M + 2)

theorem parity_step {a b x e u v w : ℕ} {Y N : Parts}
    (hu : 3 ≤ u) (hy : Bulk Y) (ha : a = x+b)
    (bal : x + 2*e + 2*Y.card = u + Y.sum)
    (cost : 1 + v = x + Y.card + e + w) (ih : ParityBound b N w) :
    ParityBound a (u ::ₘ (Y+N)) v := by
  have hs := twice_sum Y hy
  have ho := PoolSavings.oddCount_le_card Y
  obtain ⟨c, d⟩ := sum_join Y N
  unfold ParityBound at ih ⊢
  rw [PoolSavings.hsum_cons, PoolSavings.oddCount_cons, c, d]
  unfold h
  omega

/-- Phase zero begins without an opening by Bob. This changes the
right hand side of the doubled inequality by one. -/
theorem parity_start {a b x e v w : ℕ} {Y N : Parts}
    (hy : Bulk Y) (ha : a = x+b)
    (bal : x + 2*e + 2*Y.card = 0 + 1 + Y.sum)
    (cost : 1 + v = x + Y.card + e + w) (ih : ParityBound b N w) :
    hsum (Y+N) ≤ v + PoolSavings.delta a (oddCount (Y+N)) := by
  have hs := twice_sum Y hy
  have ho := PoolSavings.oddCount_le_card Y
  obtain ⟨c, d⟩ := sum_join Y N
  unfold ParityBound at ih
  rw [c, d]
  unfold PoolSavings.delta
  split_ifs <;> omega

end TripleGame
