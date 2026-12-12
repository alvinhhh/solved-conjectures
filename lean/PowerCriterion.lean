import WindowCounts

namespace PackingCutoff

variable {m r : ℕ} {π : Perm (m+r)}

theorem N_two_pos (ha : Admissible m r π) : 0 < N m r π 2 :=
  Nat.card_pos_iff.mpr ⟨pair_exists ha, inferInstance⟩

theorem power_bound (m r : ℕ) (π : Perm (m+r)) (j : ℕ) (hj : 1 ≤ j) :
    (N m r π 2)^(j-1) ≤ N m r π j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : 2 ≤ j
    · rw [Nat.succ_sub_one, show (N m r π 2)^j = (N m r π 2)^(j-1) * N m r π 2 by
        rw [← pow_succ, show j-1+1=j by omega]]
      exact (Nat.mul_le_mul_right _ (ih (by omega))).trans (successive_bound m r π j h)
    · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · simp [N_one]
      · simp

/-- An equality at the next size requires both the preceding equality
and uniqueness of the extension of every compatible pair. -/
theorem power_step (ha : Admissible m r π) (j : ℕ) (hj : 2 ≤ j) :
    N m r π (j+1) = (N m r π 2)^j ↔
    N m r π j = (N m r π 2)^(j-1) ∧ Function.Injective (split m r π j hj) := by
  rw [← successive_equality,
    show (N m r π 2)^j = (N m r π 2)^(j-1) * N m r π 2 by
      rw [← pow_succ, show j-1+1=j by omega]]
  have hs := successive_bound m r π j hj
  have hb := power_bound m r π j (by omega)
  constructor
  · intro he
    have hle : N m r π j ≤ (N m r π 2)^(j-1) :=
      Nat.le_of_mul_le_mul_right (hs.trans_eq he) (N_two_pos ha)
    exact ⟨hle.antisymm hb, he.trans (congrArg (· * N m r π 2) (hb.antisymm hle))⟩
  · rintro ⟨he, h⟩
    exact h.trans (congrArg (· * N m r π 2) he)

/-- The two geometric implications needed to turn a family of witnesses
into the exact power criterion. A witness of length t uses t+2 windows. -/
structure Obstruction (m r : ℕ) (π : Perm (m+r)) (W : ℕ → Prop) : Prop where
  detect : ∀ j (hj : 2 ≤ j), ¬ Function.Injective (split m r π j hj) →
    ∃ t, 0 < t ∧ t+2 ≤ j+1 ∧ W t
  expose : ∀ t, 0 < t → W t →
    ∀ hj : 2 ≤ t+1, ¬ Function.Injective (split m r π (t+1) hj)

theorem power_iff_of_obstruction (ha : Admissible m r π) {W : ℕ → Prop}
    (obs : Obstruction m r π W) (j : ℕ) (hj : 1 ≤ j) :
    N m r π j = (N m r π 2)^(j-1) ↔
      ∀ t, 0 < t → t+2 ≤ j → ¬ W t := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : 2 ≤ j
    · rw [Nat.succ_sub_one, power_step ha j h, ih (by omega)]
      constructor
      · rintro ⟨prev, inj⟩ t ht htj hw
        by_cases hle : t+2 ≤ j
        · exact prev t ht hle hw
        · obtain rfl : j = t+1 := by omega
          exact obs.expose t ht hw h inj
      · intro hnone
        refine ⟨fun t ht htj => hnone t ht (by omega), ?_⟩
        by_contra hbad
        obtain ⟨t, ht, htj, hw⟩ := obs.detect j h hbad
        exact hnone t ht htj hw
    · have vacuous : ∀ t, 0 < t → t+2 ≤ j+1 → ¬ W t := by
        intro t ht htj
        omega
      refine ⟨fun _ => vacuous, fun _ => ?_⟩
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · simp [N_one]
      · simp

end PackingCutoff

#print axioms PackingCutoff.N_two_pos
#print axioms PackingCutoff.power_bound
#print axioms PackingCutoff.power_step
#print axioms PackingCutoff.power_iff_of_obstruction
