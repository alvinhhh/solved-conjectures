import AverageBlocks
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Transport.Average
open Filter

private theorem choose_group {k L : ℕ} (hk : 2 ≤ k) (hL : k ≤ L) :
    ∃ t : ℕ, 0 < t ∧ k.factorial ∣ t - 1 ∧ k * t ≤ L ∧ L ≤ k * t + k * k.factorial := by
  let m := k * k.factorial
  have hm : 0 < m := Nat.mul_pos (by omega) k.factorial_pos
  refine ⟨k.factorial * ((L - k) / m) + 1, by omega, ?_, ?_⟩
  · rw [Nat.add_sub_cancel]
    exact dvd_mul_right _ _
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
  have h := Nat.mod_add_div (L - k) m
  have h' := Nat.mod_lt (L - k) hm
  change m * ((L - k) / m) + k ≤ L ∧ L ≤ m * ((L - k) / m) + k + m
  omega

private theorem combine {k t L r d c q : ℝ} (hk : 0 < k) (ht : 0 ≤ t)
    (hr : 0 ≤ r) (hd : 0 ≤ d) (hc : 0 ≤ c)
    (h₁ : k * t ≤ L) (h₂ : L ≤ k * t + c)
    (h : t ^ 2 ≤ q * k * (k - 1) + r * t ^ 2 + d * (2 * c) * t) :
    L ^ 2 ≤ (t * t + k * q) * k * (k - 1) + r * k⁻¹ * L ^ 2 +
      (d + 1) * (2 * c) * L := by
  have hL : 0 ≤ L := (mul_nonneg hk.le ht).trans h₁
  have loss : L ^ 2 ≤ (k * t) ^ 2 + 2 * c * L := by
    linarith only [mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr h₂)
      (show 0 ≤ L + k * t by positivity), mul_le_mul_of_nonneg_left h₁ hc]
  have scale : r * k⁻¹ * (k * t) ^ 2 = k * (r * t ^ 2) := by
    field_simp
  have tail := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hk.le ht) h₁ 2)
    (show 0 ≤ r * k⁻¹ by positivity)
  rw [scale] at tail
  linarith only [loss, tail, mul_le_mul_of_nonneg_left h hk.le,
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ d * (2 * c) by positivity)]

private theorem empty_packing (k L : ℕ) : Packing k (L := L) ∅ := by
  constructor <;> simp

/-- Stopping after d levels leaves a geometric term and a linear rounding loss. -/
theorem packing_depth {k : ℕ} (hk : 2 ≤ k) (d L : ℕ) :
    ∃ P : Finset (Finset (Fin L)), Packing k P ∧
      (L : ℝ) ^ 2 ≤ (P.card : ℝ) * k * ((k : ℝ) - 1) +
        ((k : ℝ)⁻¹) ^ d * L ^ 2 + d * (2 * (k * (k.factorial : ℝ))) * L := by
  induction d generalizing L with
  | zero =>
    exact ⟨∅, empty_packing k L, by simp⟩
  | succ d ih =>
    have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    by_cases hl : k ≤ L
    · obtain ⟨t, ht, hmod, h₁, h₂⟩ := choose_group hk hl
      let : NeZero t := ⟨ht.ne'⟩
      obtain ⟨Q, hQ, h⟩ := ih t
      obtain ⟨P, hP, hcard⟩ := packing_step hk hmod h₁ hQ
      refine ⟨P, hP, ?_⟩
      rw [hcard, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_succ, pow_succ]
      exact combine hk' (Nat.cast_nonneg t) (pow_nonneg (inv_nonneg.mpr hk'.le) d)
        (Nat.cast_nonneg d) (by positivity)
        (by exact_mod_cast h₁) (by exact_mod_cast h₂) h
    · refine ⟨∅, empty_packing k L, ?_⟩
      rw [Finset.card_empty, Nat.cast_zero, zero_mul, zero_mul, zero_add]
      have h₁ : (L : ℝ) ≤ k * (k.factorial : ℝ) := by
        exact_mod_cast (show L ≤ k * k.factorial from
          (le_of_not_ge hl).trans (Nat.le_mul_of_pos_right k k.factorial_pos))
      have h₂ : (1 : ℝ) ≤ ↑(d + 1 : ℕ) := by exact_mod_cast Nat.succ_pos d
      have h₃ : (L : ℝ) ≤ ↑(d + 1 : ℕ) * (2 * (k * (k.factorial : ℝ))) := by
        exact h₁.trans ((by linarith [Nat.cast_nonneg (α := ℝ) L] :
          (k : ℝ) * k.factorial ≤ 2 * (k * (k.factorial : ℝ))).trans
          (le_mul_of_one_le_left (by positivity) h₂))
      rw [sq (L : ℝ)]
      exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right h₃ (by positivity))

theorem eventually_packing {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∃ P : Finset (Finset (Fin L)), Packing k P ∧
      (1 - ε) * L * ((L : ℝ) - 1) ≤ (P.card : ℝ) * k * ((k : ℝ) - 1) := by
  have hk' : (1 : ℝ) < k := by exact_mod_cast hk
  have he := half_pos hε
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one he (inv_lt_one_of_one_lt₀ hk')
  let C : ℝ := d * (2 * (k * (k.factorial : ℝ)))
  obtain ⟨N, hN⟩ := exists_nat_gt (C / (ε / 2))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with L hL hL'
  have h₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL'
  have h₀ : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  by_cases hε' : ε ≤ 1
  · obtain ⟨P, hP, h⟩ := packing_depth hk d L
    refine ⟨P, hP, ?_⟩
    have hc : C ≤ (L : ℝ) * (ε / 2) :=
      (div_le_iff₀ he).mp (hN.le.trans (by exact_mod_cast hL))
    have hlin := mul_le_mul_of_nonneg_right hc h₀
    have hquad := mul_le_mul_of_nonneg_right hd.le (sq_nonneg (L : ℝ))
    dsimp [C] at hlin
    linarith only [hlin, hquad, h, mul_nonneg (sub_nonneg.mpr hε') h₀]
  · refine ⟨∅, empty_packing k L, ?_⟩
    rw [Finset.card_empty, Nat.cast_zero, zero_mul, zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hε')) h₀)
      (sub_nonneg.mpr h₁)

end Transport.Average
