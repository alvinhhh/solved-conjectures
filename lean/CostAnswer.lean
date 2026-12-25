/-
Conjecture 1 of Freixas and Kurz, arXiv:1411.0944, and its strong-game version (Section 6):
for `P = (Bz^r, PGI^r)` and `n ≥ 2` the cost of local monotonicity on weighted games with at
most `n` voters is `max 0 ((n - 3) / (n - 1))`, and it is the same on strong weighted games.
-/
import CostMix
import CostLower

namespace CostGames

open Finset

/-- A natural-number representation is a real representation. -/
theorem weighted_isWeighted {α : Type*} {q : ℕ} (hq : 0 < q) (w : α → ℕ) :
    Weighted (weighted q w) := by
  refine ⟨(q : ℝ), fun i => (w i : ℝ), Nat.cast_pos.2 hq, fun i => Nat.cast_nonneg _,
    fun S => ?_⟩
  rw [weighted_win, ← Nat.cast_sum, Nat.cast_le]

/-- In `[2; 2, 1, …, 1]` a losing coalition omits the heavy voter, so its complement wins. -/
theorem lw_strong {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Strong (weighted 2 (lw a)) := fun S hS =>
  (lw_win a Sᶜ).2 (Or.inl (Finset.mem_compl.2 ((lw_lose a S).1 hS).1))

theorem lw_weightedGames {k : ℕ} (a : Fin k) : WeightedGames k (weighted 2 (lw a)) :=
  ⟨lw_simple a, weighted_isWeighted Nat.two_pos (lw a)⟩

theorem lw_strongWeightedGames {k : ℕ} (a : Fin k) :
    StrongWeightedGames k (weighted 2 (lw a)) :=
  ⟨lw_simple a, weighted_isWeighted Nat.two_pos (lw a), lw_strong a⟩

/-- A multiplier that is locally monotonic on `[2; 2, 1, …, 1]` is at least
`(n - 3) / (n - 1)`. -/
theorem le_of_locallyMonotonic_lw {n : ℕ} (hn : 3 ≤ n) {a b : Fin n} (hab : a ≠ b) {β : ℝ}
    (h : LocallyMonotonic β (weighted 2 (lw a))) :
    ((n : ℝ) - 3) / ((n : ℝ) - 1) ≤ β := by
  have hw : lw a b ≤ lw a a := by
    rw [lw_self, lw_ne hab.symm]
    exact Nat.le_succ 1
  have h1 := h a b (weighted_dominates 2 (lw a) hw)
  unfold mix at h1
  rw [lw_bz_self, lw_pgi_self, lw_bz_other hab, lw_pgi_other hab, Fintype.card_fin,
    Nat.cast_sub (show 2 ≤ n by omega), Nat.cast_one, Nat.cast_ofNat] at h1
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  refine (div_le_iff₀ hpos).2 ?_
  linarith

/-- The value is the least threshold for every class containing the games `[2; 2, 1, …, 1]`. -/
theorem isLeast_thresholds (C : (k : ℕ) → Game (Fin k) → Prop)
    (hC : ∀ (k : ℕ) (a : Fin k), C k (weighted 2 (lw a))) {n : ℕ} (hn : 2 ≤ n) :
    IsLeast (thresholds C n) (max 0 (((n : ℝ) - 3) / ((n : ℝ) - 1))) := by
  refine ⟨value_mem_thresholds C hn, fun β hβ => max_le hβ.1.1 ?_⟩
  by_cases h3 : 3 ≤ n
  · have hab : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h =>
      Nat.zero_ne_one (congrArg Fin.val h)
    exact le_of_locallyMonotonic_lw h3 hab
      (hβ.2 β le_rfl hβ.1.2 n le_rfl _ (hC n _))
  · have h2 : n = 2 := by omega
    refine le_trans ?_ hβ.1.1
    rw [h2]
    norm_num

/-- **Conjecture 1** (Freixas–Kurz, arXiv:1411.0944), and the same value for strong games. -/
theorem conjecture_one (n : ℕ) (hn : 2 ≤ n) :
    IsLeast (thresholds WeightedGames n) (max 0 (((n : ℝ) - 3) / ((n : ℝ) - 1))) ∧
      IsLeast (thresholds StrongWeightedGames n)
        (max 0 (((n : ℝ) - 3) / ((n : ℝ) - 1))) :=
  ⟨isLeast_thresholds WeightedGames (fun _ a => lw_weightedGames a) hn,
    isLeast_thresholds StrongWeightedGames (fun _ a => lw_strongWeightedGames a) hn⟩

end CostGames

#print axioms CostGames.weighted_isWeighted
#print axioms CostGames.lw_strong
#print axioms CostGames.lw_weightedGames
#print axioms CostGames.lw_strongWeightedGames
#print axioms CostGames.le_of_locallyMonotonic_lw
#print axioms CostGames.isLeast_thresholds
#print axioms CostGames.conjecture_one
