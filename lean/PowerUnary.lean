import PowerCover
import PowerEnding
import PowerSchedule

namespace RationalPower.Balance

variable {α : Type*} [DecidableEq α]

private lemma unary_fac (a : α) {n j : ℕ} (hj : j ≤ n) :
    (Fac (fun _ => a) n j).card = 1 := by
  have hf : Fac (fun _ => a) n j = {block (fun _ => a) 0 j} := by
    ext y
    rw [mem_fac, Finset.mem_singleton]
    constructor
    · rintro ⟨i, _, rfl⟩
      rfl
    · rintro rfl
      exact ⟨0, by omega, rfl⟩
  rw [hf, Finset.card_singleton]

private lemma unary_covers (a : α) (n : ℕ) :
    Covers (fun _ => a) n [((1, n), fun _ => a)] := by
  constructor
  · intro z hz
    rw [List.mem_singleton] at hz
    subst z
    intro h
    obtain ⟨i, hi, _⟩ := (mem_factors _ _ _).mp h
    rw [block_length] at hi
    change i + (n + 1) ≤ n at hi
    omega
  · intro y hy
    obtain ⟨h, p, _, hp, hl, _⟩ := (mem_below _ _ _ _).mp hy
    obtain ⟨i, _, he⟩ := (mem_factors _ _ _).mp h
    refine ⟨((1, n), fun _ => a), List.mem_singleton.mpr rfl, 0, Nat.zero_lt_one, ?_, he.symm⟩
    change 2 * 1 ≤ y.length
    omega

theorem unary_data (a : α) (n : ℕ) (hn : 3 ≤ n) (φ : ℝ) :
    Covers (fun _ => a) n [((1, n), fun _ => a)] ∧
    (∀ j ∈ Finset.Ico 0 (n + 1), active [(1, n)] j ≤
      1 + (((Fac (fun _ => a) n (j + 1)).card : ℝ) - (Fac (fun _ => a) n j).card)) ∧
    (∀ i ∈ Finset.Ico 0 (n + 1), ((Fac (fun _ => a) n (i + 1)).card : ℝ) -
      (Fac (fun _ => a) n i).card < 0 → ∀ j ∈ Finset.Ico i (n + 1), active [(1, n)] j = 0) ∧
    (Fac (fun _ => a) n 0).card = 1 ∧
    (∀ b : ℕ → ℝ, Schedule φ b (bill [(1, n)] charge) 0) ∧
    Ending 0 (n + 1) n 1 (bill [(1, n)] charge) := by
  refine ⟨unary_covers a n, ?_, ?_, unary_fac a (Nat.zero_le n), ?_, ?_⟩
  · intro j hj
    have hle : j ≤ n := Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2
    rw [unary_fac a hle]
    rcases hle.eq_or_lt with rfl | hlt
    · simp [active, bill, Fac]
    · rw [unary_fac a (Nat.succ_le_of_lt hlt)]
      simp only [active, bill, List.map_singleton, List.sum_singleton, sub_self, add_zero]
      split <;> simp
  · intro i _ hneg j hj
    have hi : n ≤ i := by
      by_contra! h
      rw [unary_fac a (Nat.succ_le_of_lt h), unary_fac a h.le, sub_self] at hneg
      exact lt_irrefl _ hneg
    have hjn : ¬ j < n := not_lt.mpr (hi.trans (Finset.mem_Ico.mp hj).1)
    simp [active, bill, hjn]
  · intro b
    exact ⟨0, fun _ => 0, fun _ => 0, rfl, rfl, rfl, le_rfl,
      fun i hi => (Nat.not_lt_zero i hi).elim, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  · refine Or.inr (Or.inl ⟨1, le_rfl, ?_⟩)
    intro j _
    by_cases hj : 1 ≤ j
    · simp [bill, hj]
    · have he : j = 0 := by omega
      subst j
      have hz : 0 ≤ charge 0 1 := le_min (Nat.cast_nonneg _) (le_max_left _ _)
      simpa [bill, show 0 < n by omega] using hz

end RationalPower.Balance
