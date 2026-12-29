import TripleData

set_option autoImplicit false
set_option warningAsError true

namespace TripleGame
open BobGame

private theorem classify (U : Parts) (h : ∀ r ∈ U, r = 1 ∨ 3 ≤ r) :
    ∃ (a : ℕ) (M : Parts), U = board a M ∧ Bulk M := by
  induction U using Multiset.induction_on with
  | empty => exact ⟨0, 0, by simp [board], by simp [Bulk]⟩
  | @cons r U ih =>
    obtain ⟨a, M, eq, hm⟩ := ih (fun t ht => h t (Multiset.mem_cons_of_mem ht))
    rcases h r (Multiset.mem_cons_self _ _) with rfl | hr
    · exact ⟨a+1, M, by rw [eq, board, board, Multiset.replicate_succ, Multiset.cons_add], hm⟩
    · refine ⟨a, r ::ₘ M, by rw [eq, board_cons], ?_⟩
      intro t ht
      rcases Multiset.mem_cons.mp ht with rfl | ht
      · exact hr
      · exact hm t ht

private theorem singles (a : ℕ) (M : Parts) (hm : Bulk M) :
    (board a M).count 1 = a := by
  have h1 : 1 ∉ M := by
    intro h
    have := hm 1 h
    omega
  rw [board, Multiset.count_add, Multiset.count_replicate_self,
    Multiset.count_eq_zero.mpr h1, Nat.add_zero]

theorem split_board {a : ℕ} {M U R : Parts} (hm : Bulk M) (he : board a M = U + R) :
    ∃ (x b : ℕ) (Y N : Parts), a = x+b ∧ M = Y+N ∧ Bulk Y ∧ Bulk N ∧
      U = board x Y ∧ R = board b N := by
  have h : ∀ r ∈ U+R, r = 1 ∨ 3 ≤ r := by
    rw [← he]
    intro r hr
    rw [board, Multiset.mem_add, Multiset.mem_replicate] at hr
    exact hr.imp And.right (hm r)
  obtain ⟨x, Y, hQ, hy⟩ := classify U (fun r hr => h r (Multiset.mem_add.mpr (.inl hr)))
  obtain ⟨b, N, hR, hn⟩ := classify R (fun r hr => h r (Multiset.mem_add.mpr (.inr hr)))
  rw [hQ, hR, ← board_join] at he
  have hs := congrArg (Multiset.count 1) he
  rw [singles a M hm, singles (x+b) (Y+N) (by
    intro r hr
    exact (Multiset.mem_add.mp hr).elim (hy r) (hn r))] at hs
  rw [hs, board, board] at he
  exact ⟨x, b, Y, N, hs, add_left_cancel he, hy, hn, hQ, hR⟩

/-- Follow Alice up to the next turn at which Bob has an empty pool.
The singleton and nonsingleton openings are counted separately. -/
theorem phase_break (s : Scores) (a p : ℕ) (M : Parts) (hm : Bulk M) :
    a + M.card - 1 ≤ s.A (board a M) p ∨
    ∃ (x b e : ℕ) (Y N : Parts), a = x+b ∧ M = Y+N ∧ Bulk Y ∧ Bulk N ∧
      x + 2*e + 2*Y.card = p + 1 + Y.sum ∧
      1 + s.A (board a M) p = x + Y.card + e + s.B (board b N) 0 := by
  rcases extract_prefix s (pool_rule s) _ p (board_good a hm) with
    rush | ⟨Q, e, R, part, _, bal, score⟩
  · left
    rwa [board_card] at rush
  right
  obtain ⟨x, b, Y, N, ha, eq, hy, hn, hQ, rfl⟩ := split_board hm part
  refine ⟨x, b, e, Y, N, ha, eq, hy, hn, ?_, ?_⟩
  · rw [split_cost] at bal
    have hl := congrArg Multiset.card hQ
    rw [board_card] at hl
    change Q.length = x + Y.card at hl
    have hs := congrArg Multiset.sum hQ
    rw [board, Multiset.sum_add] at hs
    change Q.sum = (List.replicate x 1 : List ℕ).sum + Y.sum at hs
    rw [ones_sum] at hs
    omega
  · have hl := congrArg Multiset.card hQ
    rw [board_card] at hl
    change Q.length = x + Y.card at hl
    have pos : 0 < Q.length + e := by
      cases Q with
      | nil =>
        rw [split_cost] at bal
        simp only [List.sum_nil, List.length_nil] at bal ⊢
        omega
      | cons r Q => simp only [List.length_cons]; omega
    omega

end TripleGame
