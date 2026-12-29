import TripleLedger
import TriplePhase

set_option autoImplicit false
set_option warningAsError true

namespace TripleGame
open BobGame
open PoolSavings (hsum oddCount)

/-- A last opening of size t ≥ 4, preceded by j other Bob openings.
The spill and the j layers of height t record a lower bound on the
singleton and inner moves necessary to reach it. -/
def LastLarge (a : ℕ) (M : Parts) (v : ℕ) : Prop :=
  ∃ t j e : ℕ, 4 ≤ t ∧ t ∈ M ∧ j < tall M ∧
    spill t M + t*j ≤ a + 2*e ∧ a + M.card + e ≤ v + 2*j + 2

theorem large_step {a b x e u v w : ℕ} {Y N : Parts}
    (hb : Bounded u (Y+N)) (hy : Bulk Y) (ha : a = x+b)
    (bal : x + 2*e + 2*Y.card = u + Y.sum)
    (cost : 1 + v = x + Y.card + e + w) (ih : LastLarge b N w) :
    LastLarge a (u ::ₘ (Y+N)) v := by
  obtain ⟨t, j, f, ht, mem, lt, sp, sz⟩ := ih
  have hn : t ∈ Y+N := Multiset.mem_add.mpr (.inr mem)
  have hu := hb t hn
  have h4 : 4 ≤ u := by omega
  refine ⟨t, j+1, e+f, ht, Multiset.mem_cons_of_mem hn, ?_, ?_, ?_⟩
  · rw [tall_cons, tall_add, ite_eq_left h4]
    omega
  · have hp := spill_charge (t := t) (by omega) hy
    rw [spill_cons, spill_add, Nat.mul_succ]
    omega
  · rw [Multiset.card_cons, Multiset.card_add]
    omega

theorem at_rush (a u v : ℕ) (N : Parts) (hu : 3 ≤ u) (hn : Bulk N) (hb : Bounded u N)
    (rush : a + N.card - 1 ≤ v) :
    ParityBound a (u ::ₘ N) v ∨ LastLarge a (u ::ₘ N) v := by
  by_cases h : 4 ≤ u
  · right
    refine ⟨u, 0, 0, h, Multiset.mem_cons_self _ _, ?_, ?_, ?_⟩
    · rw [tall_cons, ite_eq_left h]
      omega
    · rw [spill_cons, spill_zero hb, Nat.mul_zero]
      omega
    · rw [Multiset.card_cons]
      omega
  · have eq : u = 3 := by omega
    subst u
    obtain ⟨c, d⟩ := threes N hn hb
    left
    right
    rw [PoolSavings.hsum_cons, PoolSavings.oddCount_cons, c, d]
    change 1 + N.card ≤ v + 2 ∧ 2 * (1 + N.card) + a ≤ 2 * v + (N.card + 1) + 2
    omega

theorem greatest {M : Parts} (hne : M ≠ 0) :
    ∃ (u : ℕ) (N : Parts), M = u ::ₘ N ∧ Bounded u N := by
  obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hne
  have h : M.toFinset.Nonempty := ⟨r, Multiset.mem_toFinset.mpr hr⟩
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image M.toFinset id h
  refine ⟨u, M.erase u, (Multiset.cons_erase (Multiset.mem_toFinset.mp hu)).symm, ?_⟩
  intro t ht
  exact hmax t (Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase ht))

/-- On a Bob turn with no pool, either the parity estimate applies,
or a final opening of size at least four supplies a prefix bound. -/
theorem bob_boundary (s : Scores) (a : ℕ) (M : Parts) (hm : Bulk M) :
    ParityBound a M (s.B (board a M) 0) ∨ LastLarge a M (s.B (board a M) 0) := by
  generalize hc : M.card = k
  induction k using Nat.strong_induction_on generalizing M a with
  | h k ih =>
    by_cases hz : M = 0
    · subst M
      exact Or.inl (Or.inl (Nat.zero_le _))
    obtain ⟨u, L, rfl, hb⟩ := greatest hz
    have hu := hm u (Multiset.mem_cons_self _ _)
    have hl : Bulk L := fun r hr => hm r (Multiset.mem_cons_of_mem hr)
    rw [board_cons, right_size s (by omega) (board_good a hl)
      (Or.inl ⟨hu, board_top a u (by omega) hb⟩)]
    rcases phase_break s a (u-1) L hl with
      rush | ⟨x, b, e, Y, N, ha, rfl, hy, hn, bal, cost⟩
    · exact at_rush a u _ L hu hl hb rush
    rw [Multiset.card_cons, Multiset.card_add] at hc
    rw [Nat.sub_add_cancel (show 1 ≤ u by omega)] at bal
    rcases ih N.card (by omega) b N hn rfl with hp | hg
    · exact Or.inl (parity_step hu hy ha bal cost hp)
    · exact Or.inr (large_step hb hy ha bal cost hg)

end TripleGame
