import BobValues

set_option autoImplicit false
set_option warningAsError true

namespace BobGame

theorem rush_rule (s : Scores) : Rush s := by
  intro U p good
  generalize hn : U.card = n
  induction n using Nat.strong_induction_on generalizing U p with
  | h n ih =>
    induction U using Multiset.induction_on with
    | empty => simp [s.a_nil]
    | @cons a V _ =>
      rw [Multiset.card_cons] at hn
      obtain ⟨ha, hV⟩ : 0 < a ∧ Good V := by
        simpa [Good, Multiset.mem_cons] using good
      refine (s.a_open a V p ha hV).trans ?_
      by_cases h0 : V = 0
      · rw [h0, s.b_nil]
        exact Nat.zero_le _
      rcases s.b_best V (p + (a-1)) hV h0 with ⟨q, _, best⟩ | ⟨b, W, rfl, best⟩
      · have pos := Multiset.card_pos.mpr h0
        have le := ih V.card (by omega) V q hV rfl
        omega
      · rw [Multiset.card_cons] at hn
        have hW : Good W := fun r hr => hV r (Multiset.mem_cons_of_mem hr)
        rw [best]
        exact (ih W.card (by omega) W _ hW rfl).trans (by omega)

theorem largest_rule (s : Scores)
    (cmp : ∀ (n a b : ℕ) (W : Parts), LargestBelow s n → W.card < n →
      3 ≤ a → 0 < b → b ≤ a → Good W → Bounded a W →
      s.A (a ::ₘ W) (b-1) ≤ s.A (b ::ₘ W) (a-1))
    (a : ℕ) (U : Parts) (ha : 3 ≤ a) (good : Good U) (bound : Bounded a U) :
    s.B (a ::ₘ U) 0 = s.A U (a-1) := by
  generalize hn : U.card = n
  induction n using Nat.strong_induction_on generalizing a U with
  | h n ih =>
    have below : LargestBelow s n := by
      intro r V hr hV hbound lt
      exact ih V.card lt r V hr hV hbound rfl
    have pos : 0 < a := by omega
    have full : Good (a ::ₘ U) := by
      intro r hr
      rcases Multiset.mem_cons.mp hr with rfl | h
      · exact pos
      · exact good r h
    refine le_antisymm ?_ (by simpa using s.b_open a U 0 pos good)
    rcases s.b_best _ 0 full Multiset.cons_ne_zero with
      ⟨q, hq, _⟩ | ⟨b, V, he, best⟩
    · omega
    rw [best, Nat.zero_add]
    rcases Multiset.cons_eq_cons.mp he with ⟨rfl, rfl⟩ | ⟨_, W, rfl, rfl⟩
    · exact le_rfl
    · rw [Multiset.card_cons] at hn
      exact cmp n a b W below (by omega) ha (good b (Multiset.mem_cons_self ..))
        (bound b (Multiset.mem_cons_self ..))
        (fun r hr => good r (Multiset.mem_cons_of_mem hr))
        (fun r hr => bound r (Multiset.mem_cons_of_mem hr))

end BobGame
