import RoomProbeModel

/-!
# Forward sets on the cycle

The definition of `Forward` avoids modular arithmetic; here it is identified with the cyclic
description: `b` is `a + j` modulo `2 * n` for some `1 ≤ j ≤ n - 1`.
-/

namespace RoomProbe

theorem forward_iff_mod {n : Nat} (a b : Agent n) :
    Forward a b ↔ ∃ j, 1 ≤ j ∧ j + 1 ≤ n ∧ b.val = (a.val + j) % (2 * n) := by
  have ha := a.isLt
  have hb := b.isLt
  constructor
  · rintro ⟨j, h1, h2, h3 | h3⟩
    · have hlt : a.val + j < 2 * n := by omega
      refine ⟨j, h1, h2, ?_⟩
      rw [Nat.mod_eq_of_lt hlt]
      exact h3
    · refine ⟨j, h1, h2, ?_⟩
      rw [← h3, Nat.add_mod_right]
      exact (Nat.mod_eq_of_lt hb).symm
  · rintro ⟨j, h1, h2, h3⟩
    by_cases hlt : a.val + j < 2 * n
    · rw [Nat.mod_eq_of_lt hlt] at h3
      exact ⟨j, h1, h2, Or.inl h3⟩
    · have h5 : a.val + j = (a.val + j - 2 * n) + 2 * n := by omega
      have hlt2 : a.val + j - 2 * n < 2 * n := by omega
      rw [h5, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2] at h3
      exact ⟨j, h1, h2, Or.inr (by omega)⟩

end RoomProbe

#print axioms RoomProbe.forward_iff_mod
