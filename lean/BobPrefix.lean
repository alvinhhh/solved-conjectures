import BobValues

set_option autoImplicit false
set_option warningAsError true

namespace BobGame

private theorem prefix_pos (Q : List ℕ) (e p : ℕ)
    (h : (p : ℤ) + (delta Q e).sum = -1) : 0 < Q.length + e := by
  cases Q with
  | nil =>
    cases e with
    | zero =>
      change (p : ℤ) + 0 = -1 at h
      omega
    | succ e => omega
  | cons r Q => rw [List.length_cons]; omega

/-- Follow an optimal Alice move and each available pool reply until
Alice opens the last part or leaves Bob with an empty pool. -/
theorem extract_prefix (s : Scores) (pool : Pool s) : Prefix s := by
  intro U p hU
  generalize hn : U.sum + p = n
  induction n using Nat.strong_induction_on generalizing U p with
  | h n ih =>
    by_cases h0 : U = 0
    · left
      simp [h0]
    rcases s.a_best U p hU h0 with ⟨q, rfl, ha⟩ | ⟨r, V, rfl, ha⟩
    · cases q with
      | zero =>
        right
        refine ⟨[], 1, U, by simp, h0, ?_, ?_⟩
        · simp [delta]
        · simpa using ha
      | succ q =>
        rw [pool U q hU h0] at ha
        rcases ih (U.sum + q) (by omega) U q hU rfl with
          rush | ⟨Q, e, R, hpart, hR, hd, hs⟩
        · left
          omega
        right
        have hpos := prefix_pos Q e q hd
        refine ⟨Q, e + 1, R, hpart, hR, ?_, ?_⟩
        · simp only [delta, List.sum_append, List.replicate_succ, List.sum_cons] at hd ⊢
          omega
        · omega
    · have hr := hU r (Multiset.mem_cons_self _ _)
      have hV : Good V := fun t ht => hU t (Multiset.mem_cons_of_mem ht)
      by_cases hv : V = 0
      · left
        simp [hv]
      cases hq : p + (r - 1) with
      | zero =>
        rw [hq] at ha
        right
        refine ⟨[r], 0, V, ?_, hv, ?_, ?_⟩
        · rw [← Multiset.cons_coe, Multiset.cons_add, Multiset.coe_nil, zero_add]
        · change (p : ℤ) + ((r : ℤ) - 2 + 0) = -1
          omega
        · simpa using ha
      | succ q =>
        rw [hq, pool V q hV hv] at ha
        rw [Multiset.sum_cons] at hn
        rcases ih (V.sum + q) (by omega) V q hV rfl with
          rush | ⟨Q, e, R, hpart, hR, hd, hs⟩
        · left
          rw [Multiset.card_cons]
          omega
        right
        have hpos := prefix_pos Q e q hd
        refine ⟨r :: Q, e, R, ?_, hR, ?_, ?_⟩
        · rw [← Multiset.cons_coe, Multiset.cons_add, hpart]
        · change (p : ℤ) + (((r : ℤ) - 2) :: delta Q e).sum = -1
          rw [List.sum_cons]
          omega
        · rw [List.length_cons]
          omega


end BobGame
