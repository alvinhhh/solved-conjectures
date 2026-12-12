import Mathlib.Computability.NFA

namespace BinomialRows.Weighted

private theorem run_to {ι α σ : Type*} (M : NFA α σ)
    (p w : ℕ → ι → List α) (r : ℕ) (terminal : ι → σ)
    (hp : ∀ b, b < r → ∀ i, p (b+1) i = p b i ++ w b i)
    (hf : ∀ i, terminal i ∈ M.eval (p r i)) :
    ∃ c : ℕ → ι → σ, (∀ b, b ≤ r → ∀ i, c b i ∈ M.eval (p b i)) ∧
      (∀ b, b < r → ∀ i, c (b+1) i ∈ M.evalFrom {c b i} (w b i)) ∧
      c r = terminal := by
  induction r generalizing terminal with
  | zero =>
    refine ⟨fun _ => terminal, ?_, ?_, rfl⟩
    · intro b hb
      rw [Nat.eq_zero_of_le_zero hb]
      exact hf
    · intro b hb
      exact (Nat.not_lt_zero b hb).elim
  | succ r ih =>
    have hpred : ∀ i, ∃ s ∈ M.eval (p r i), terminal i ∈ M.evalFrom {s} (w r i) := by
      intro i
      have hi := hf i
      rw [hp r (Nat.lt_succ_self r) i, NFA.eval, NFA.evalFrom_append] at hi
      exact NFA.mem_evalFrom_iff_exists.mp hi
    obtain ⟨prev, hprev⟩ := Classical.axiomOfChoice hpred
    obtain ⟨c, hc, hstep, hend⟩ := ih prev
      (fun b hb => hp b (Nat.lt_succ_of_lt hb)) (fun i => (hprev i).1)
    refine ⟨fun b => if b ≤ r then c b else terminal, ?_, ?_, ?_⟩
    · intro b hb i
      rcases Nat.lt_or_eq_of_le hb with hb | rfl
      · simp only [ite_eq_left (Nat.le_of_lt_succ hb)]
        exact hc b (Nat.le_of_lt_succ hb) i
      · simp only [ite_eq_right (Nat.not_succ_le_self r)]
        exact hf i
    · intro b hb i
      simp only [ite_eq_left (Nat.le_of_lt_succ hb)]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb) with h | rfl
      · simp only [ite_eq_left (Nat.succ_le_of_lt h)]
        exact hstep b h i
      · simp only [ite_eq_right (Nat.not_succ_le_self b), hend]
        exact (hprev i).2
    · exact ite_eq_right (Nat.not_succ_le_self r)

/-- Choose compatible cut states on an accepting run for every indexed word. -/
theorem split_run {ι α σ : Type*} (M : NFA α σ) (r : ℕ) (p w : ℕ → ι → List α)
    (hp : ∀ b, b < r → ∀ i, p (b+1) i = p b i ++ w b i)
    (hf : ∀ i, p r i ∈ M.accepts) :
    ∃ c : ℕ → ι → σ, (∀ b, b ≤ r → ∀ i, c b i ∈ M.eval (p b i)) ∧
      (∀ b, b < r → ∀ i, c (b+1) i ∈ M.evalFrom {c b i} (w b i)) ∧
      (∀ i, c r i ∈ M.accept) := by
  have hlast : ∀ i, ∃ s ∈ M.accept, s ∈ M.eval (p r i) := hf
  obtain ⟨terminal, ht⟩ := Classical.axiomOfChoice hlast
  obtain ⟨c, hc, hstep, hend⟩ := run_to M p w r terminal hp (fun i => (ht i).2)
  refine ⟨c, hc, hstep, ?_⟩
  rw [hend]
  exact fun i => (ht i).1

end BinomialRows.Weighted
