import KurzMiddle
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Kurz
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]

/-- Raw swings at the fixed quota one half with normalized real weights. -/
def swingsAtHalf (w : α → ℝ) (i : α) : ℝ :=
  ∑ S ∈ (univ.erase i).powerset,
    if 1 / 2 ≤ (∑ j ∈ S, w j) + w i ∧ (∑ j ∈ S, w j) < 1 / 2 then 1 else 0

/-- The normalized Penrose–Banzhaf index at quota one half. -/
def banzhaf (w : α → ℝ) (i : α) : ℝ :=
  swingsAtHalf w i / ∑ j, swingsAtHalf w j

def normalized (m : ℕ) (i : Voter m) : ℝ :=
  (weight m i : ℝ) / (4 * (m : ℝ)^2)

theorem norm_sum (m : ℕ) (hp : 0 < m) : ∑ i, normalized m i = 1 := by
  unfold normalized
  rw [← sum_div, ← Nat.cast_sum, total_weight m hp]
  push_cast
  exact div_self (by positivity)

theorem norm_high (m : ℕ) (a : Fin m) :
    normalized m (.inl a) = (2 * (m : ℝ) + 1) / (4 * (m : ℝ)^2) := by
  simp [normalized, weight]

theorem norm_low (m : ℕ) (hp : 0 < m) (a : Fin m) :
    normalized m (.inr a) = (2 * (m : ℝ) - 1) / (4 * (m : ℝ)^2) := by
  simp [normalized, weight, Nat.cast_sub (show 1 ≤ 2*m by omega)]

theorem norm_extrema (m : ℕ) (hp : 0 < m) (a : Fin m) (i : Voter m) :
    0 < normalized m i ∧ normalized m (.inr a) ≤ normalized m i ∧
      normalized m i ≤ normalized m (.inl a) := by
  unfold normalized
  have h : 0 < weight m i := by cases i <;> simp only [weight] <;> omega
  refine ⟨by positivity, ?_, ?_⟩
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (show weight m (.inr a) ≤ weight m i by cases i <;> simp only [weight] <;> omega)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (show weight m i ≤ weight m (.inl a) by cases i <;> simp only [weight] <;> omega)

theorem norm_span (m : ℕ) (hp : 0 < m) (a : Fin m) :
    normalized m (.inl a) / normalized m (.inr a) =
      (2 * (m : ℝ) + 1) / (2 * (m : ℝ) - 1) := by
  rw [norm_high, norm_low m hp]
  exact div_div_div_cancel_right₀ (by positivity) _ _

private theorem cutoff (m : ℕ) (hp : 0 < m) (x : ℕ) :
    1 / (2 : ℝ) ≤ (x : ℝ) / (4 * (m : ℝ)^2) ↔ quota m ≤ x := by
  rw [le_div_iff₀ (by positivity), show (1:ℝ) / 2 * (4 * (m : ℝ)^2) = 2 * (m : ℝ)^2 by ring]
  unfold quota
  norm_cast

/-- Passing to normalized real weights preserves every swing, including the tie convention. -/
theorem real_swings (m : ℕ) (hp : 0 < m) (i : Voter m) :
    swingsAtHalf (normalized m) i = (raw (weight m) (quota m) i : ℝ) := by
  rw [swingsAtHalf, raw, Rat.cast_sum]
  refine sum_congr rfl ?_
  intro S _
  unfold normalized
  rw [← sum_div, ← Nat.cast_sum, ← add_div, ← Nat.cast_add]
  have hw := cutoff m hp ((∑ j ∈ S, weight m j) + weight m i)
  have hl := not_congr (cutoff m hp (∑ j ∈ S, weight m j))
  simp only [not_le] at hl
  simp only [hw, hl, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one, Rat.cast_zero]

theorem banzhaf_as_counts (m : ℕ) (hp : 0 < m) (i : Voter m) :
    banzhaf (normalized m) i =
      (raw (weight m) (quota m) i : ℝ) / ((m : ℝ) * (Nat.choose (2*m) m : ℝ)) := by
  unfold banzhaf
  simp_rw [real_swings m hp]
  rw [← Rat.cast_sum, swings m hp]
  simp

#print axioms norm_sum
#print axioms norm_high
#print axioms norm_low
#print axioms norm_extrema
#print axioms norm_span
#print axioms real_swings
#print axioms banzhaf_as_counts
end Kurz
