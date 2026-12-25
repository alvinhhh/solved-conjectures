import ColourLogCharge
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Section 6: geometric growth and the end of the counting argument. -/
namespace ColourFormal
open Classical
variable {V : Type*} {G : SimpleGraph V} {W : Finset V}

/-- `N_t ≥ 3X((3/2)^{t-1} - 1)` where `X ≤ -Σ ch`. -/
theorem growth (h : Local G W) {ρ : ℕ} (hS : ∀ S r, ¬ Support G W S r ρ) {X : ℝ}
    (hX : X ≤ -((∑ v ∈ core G W, ch G W v : ℤ) : ℝ)) :
    ∀ s ≤ ρ, 3 * X * ((3 / 2 : ℝ) ^ s - 1) ≤ (numA G W (s + 1) : ℝ) - numA G W 1 := by
  intro s
  induction s with
  | zero => intro _; simp
  | succ s ih =>
    intro hs
    have h1 := ih (by omega)
    have h2 := growth_step h.minDeg hS (t := s + 1) hs
    have h3 : 3 * (((numA G W (s + 1) : ℝ) - numA G W 1) -
        ((∑ v ∈ core G W, ch G W v : ℤ) : ℝ)) ≤
        2 * ((numA G W (s + 1 + 1) : ℝ) - numA G W 1) := by exact_mod_cast h2
    rw [pow_succ]
    linarith

/-- **The counting theorem.** A nonempty graph with average degree at most `15/4 - ε` and the
local structure has a support subgraph of radius `ρ` once `(3/2)^ρ ≥ 1 + 1/(3ε)`. -/
theorem exists_support (h : Local G W) (hW : W.Nonempty) {ε : ℝ} (hε : 0 < ε)
    (hmad : (∑ v ∈ W, dg G W v : ℕ) ≤ (15 / 4 - ε) * (W.card : ℝ)) {ρ : ℕ}
    (hρ : 1 + 1 / (3 * ε) ≤ (3 / 2 : ℝ) ^ ρ) : ∃ S r, Support G W S r ρ := by
  by_contra hS
  push Not at hS
  have hn : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
  have hsum : ((∑ v ∈ W, (4 * (dg G W v : ℤ) - 15) : ℤ) : ℝ) =
      4 * ((∑ v ∈ W, dg G W v : ℕ) : ℝ) - 15 * W.card := by
    push_cast
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp; ring
  have hc : ((∑ v ∈ core G W, ch G W v : ℤ) : ℝ) ≤
      ((∑ v ∈ W, (4 * (dg G W v : ℤ) - 15) : ℤ) : ℝ) := by exact_mod_cast charge h
  have hg := growth h hS (X := 4 * ε * W.card) (by rw [hsum] at hc; linarith) ρ le_rfl
  have h1 : 4 * (W.card : ℝ) ≤ 3 * (4 * ε * W.card) * ((3 / 2 : ℝ) ^ ρ - 1) := by
    have h2 : 1 / (3 * ε) ≤ (3 / 2 : ℝ) ^ ρ - 1 := by linarith
    calc 4 * (W.card : ℝ) = 3 * (4 * ε * W.card) * (1 / (3 * ε)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h2 : (numA G W (ρ + 1) : ℝ) ≤ 4 * (core G W).card := by exact_mod_cast numA_le (ρ + 1)
  have h3 : (0 : ℝ) ≤ numA G W 1 := Nat.cast_nonneg _
  have h4 : (W.card : ℝ) ≤ (core G W).card := by linarith
  have h5 : core G W = W := Finset.eq_of_subset_of_card_le core_sub (by exact_mod_cast h4)
  have h6 : 4 * W.card ≤ ∑ v ∈ W, dg G W v := by
    rw [Nat.mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [← h5] at hv
    exact (Finset.mem_filter.mp hv).2.1
  have h7 : 4 * (W.card : ℝ) ≤ ((∑ v ∈ W, dg G W v : ℕ) : ℝ) := by exact_mod_cast h6
  nlinarith

end ColourFormal

#print axioms ColourFormal.growth
#print axioms ColourFormal.exists_support
