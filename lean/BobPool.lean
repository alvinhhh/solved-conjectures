import BobValues

set_option autoImplicit false
set_option warningAsError true

namespace BobGame

theorem pool_good_cons {r : ℕ} {V : Parts} :
    Good (r ::ₘ V) ↔ 0 < r ∧ Good V := by
  simp [Good, Multiset.mem_cons]

/-- Replacing a marked part by its full size in the pool can increase
Bob's future score by at most one, whichever player moves first. -/
theorem pool_coupling (s : Scores) (r : ℕ) (hr : 0 < r) (V : Parts) (t : ℕ)
    (hV : Good V) :
    s.A V (t + r) ≤ 1 + s.A (r ::ₘ V) t ∧
    s.B V (t + r) ≤ 1 + s.B (r ::ₘ V) t := by
  generalize hn : V.sum + t + r = n
  induction n using Nat.strong_induction_on generalizing V t with
  | h n ih =>
    by_cases h0 : V = 0
    · subst V
      simp [s.a_nil, s.b_nil]
    have hR := pool_good_cons.mpr ⟨hr, hV⟩
    constructor
    · rcases s.a_best _ t hR Multiset.cons_ne_zero with
        ⟨q, rfl, best⟩ | ⟨k, W, he, best⟩
      · rw [best, show q + 1 + r = q + r + 1 by omega]
        exact (s.a_pool V (q + r) hV).trans
          (ih _ (by omega : V.sum + q + r < n) V q hV rfl).2
      · rw [best]
        rcases Multiset.cons_eq_cons.mp he with ⟨rfl, rfl⟩ | ⟨_, U, rfl, rfl⟩
        · rw [show t + r = t + (r - 1) + 1 by omega]
          exact (s.a_pool V _ hV).trans (Nat.le_add_left _ _)
        · obtain ⟨hk, hU⟩ := pool_good_cons.mp hV
          rw [Multiset.sum_cons] at hn
          have lt : U.sum + (t + (k - 1)) + r < n := by omega
          refine (s.a_open k U (t + r) hk hU).trans ?_
          rw [show t + r + (k - 1) = t + (k - 1) + r by omega]
          exact (ih _ lt U _ hU rfl).2
    · rcases s.b_best V (t + r) hV h0 with
        ⟨q, hq, best⟩ | ⟨k, U, rfl, best⟩
      · rw [best]
        cases t with
        | zero =>
          rw [show q = 0 + (r - 1) by omega]
          exact Nat.add_le_add_left (s.b_open r V 0 hr hV) 1
        | succ u =>
          rw [show q = u + r by omega]
          have lt : V.sum + u + r < n := by omega
          exact Nat.add_le_add_left
            ((ih _ lt V u hV rfl).1.trans (s.b_pool _ u hR Multiset.cons_ne_zero)) 1
      · obtain ⟨hk, hU⟩ := pool_good_cons.mp hV
        rw [Multiset.sum_cons] at hn
        have lt : U.sum + (t + (k - 1)) + r < n := by omega
        rw [best, Multiset.cons_swap r k, show t + r + (k - 1) = t + (k - 1) + r by omega]
        exact (ih _ lt U _ hU rfl).1.trans
          (Nat.add_le_add_left (s.b_open k _ t hk (pool_good_cons.mpr ⟨hr, hU⟩)) 1)

theorem pool_rule (s : Scores) : Pool s := by
  intro U p hU h0
  refine le_antisymm ?_ (s.b_pool U p hU h0)
  rcases s.b_best U (p + 1) hU h0 with ⟨q, hq, best⟩ | ⟨r, V, rfl, best⟩
  · rw [best, show q = p by omega]
  · obtain ⟨hr, hV⟩ := pool_good_cons.mp hU
    rw [best, show p + 1 + (r - 1) = p + r by omega]
    exact (pool_coupling s r hr V p hV).1

end BobGame
