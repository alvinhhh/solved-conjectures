import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter
open scoped Topology

namespace GaussianTail

noncomputable def h (m : ℕ) (t : ℝ) : ℝ := t ^ m / (m.factorial : ℝ)

noncomputable def E (m : ℕ) (t : ℝ) : ℝ :=
  Real.exp t - ∑ j ∈ Finset.range m, h j t

/-- The sum over faces of dimension n - 2, with m = n - 3. -/
noncomputable def numerator (m : ℕ) (t : ℝ) : ℝ :=
  (m + 2 : ℝ) * h m t + ((m : ℝ) + 2) * (m + 1) / 2 * E m t

/-- The sum over faces of dimension n - 1, with m = n - 3. -/
noncomputable def denominator (m : ℕ) (t : ℝ) : ℝ :=
  t * h m t / (m + 1 : ℝ) + (m + 2 : ℝ) * (E m t - h m t)

noncomputable def ratio (m : ℕ) (t : ℝ) : ℝ := numerator m t / denominator m t

theorem h_succ (m : ℕ) (t : ℝ) :
    h (m + 1) t = t * h m t / (m + 1 : ℝ) := by
  simp only [h, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
    div_eq_mul_inv, mul_inv_rev]
  ring

theorem E_succ (m : ℕ) (t : ℝ) : E (m + 1) t = E m t - h m t := by
  unfold E
  rw [Finset.sum_range_succ, sub_add_eq_sub_sub]

theorem h_pos (m : ℕ) {t : ℝ} (ht : 0 < t) : 0 < h m t :=
  div_pos (pow_pos ht m) (Nat.cast_pos.mpr (Nat.factorial_pos m))

theorem denominator_pos (m : ℕ) {t : ℝ} (ht : 0 < t) : 0 < denominator m t := by
  rw [denominator, ← h_succ, ← E_succ]
  exact add_pos_of_pos_of_nonneg (h_pos _ ht)
    (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.sum_le_exp_of_nonneg ht.le (m + 1))))

theorem sign_identity (m : ℕ) (t : ℝ) :
    numerator m t - (m + 1 : ℝ) / 2 * denominator m t =
      h m t / 2 * (((m : ℝ) + 3) * (m + 2) - t) := by
  have hp : (m + 1 : ℝ) ≠ 0 := by positivity
  unfold numerator denominator
  field_simp; ring

theorem tendsto_h_scaled (m : ℕ) :
    Tendsto (fun t : ℝ => h m t * Real.exp (-t)) atTop (𝓝 0) := by
  have H := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).div_const (m.factorial : ℝ)
  rw [zero_div] at H
  refine H.congr fun t => ?_
  unfold h
  ring

theorem tendsto_E_scaled (m : ℕ) :
    Tendsto (fun t : ℝ => E m t * Real.exp (-t)) atTop (𝓝 1) := by
  induction m with
  | zero =>
    simpa only [E, Finset.range_zero, Finset.sum_empty, sub_zero,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1))
  | succ m ih =>
    simpa only [E_succ, sub_mul, sub_zero] using ih.sub (tendsto_h_scaled m)

theorem tendsto_ratio (m : ℕ) :
    Tendsto (ratio m) atTop (𝓝 ((m + 1 : ℝ) / 2)) := by
  have hn : Tendsto (fun t : ℝ => numerator m t * Real.exp (-t)) atTop
      (𝓝 (((m : ℝ) + 2) * (m + 1) / 2)) := by
    simpa only [numerator, add_mul, mul_assoc, mul_zero, zero_add, mul_one] using
      ((tendsto_h_scaled m).const_mul (m + 2 : ℝ)).add
        ((tendsto_E_scaled m).const_mul (((m : ℝ) + 2) * (m + 1) / 2))
  have hd : Tendsto (fun t : ℝ => denominator m t * Real.exp (-t)) atTop
      (𝓝 (m + 2 : ℝ)) := by
    simpa only [denominator, ← h_succ, ← E_succ, add_mul, mul_assoc, zero_add, mul_one] using
      (tendsto_h_scaled (m + 1)).add ((tendsto_E_scaled (m + 1)).const_mul (m + 2 : ℝ))
  have hp : (m + 2 : ℝ) ≠ 0 := by positivity
  have H := hn.div hd hp
  rw [show ((m : ℝ) + 2) * (m + 1) / 2 / (m + 2) = (m + 1 : ℝ) / 2 by
    rw [mul_div_assoc, mul_div_cancel_left₀ _ hp]] at H
  exact H.congr fun t =>
    mul_div_mul_right (numerator m t) (denominator m t) (Real.exp_pos (-t)).ne'

theorem ratio_lt_limit (m : ℕ) {t : ℝ} (ht : ((m : ℝ) + 3) * (m + 2) < t) :
    ratio m t < (m + 1 : ℝ) / 2 := by
  have ht' : 0 < t := lt_trans (by positivity) ht
  rw [ratio, div_lt_iff₀ (denominator_pos m ht'), ← sub_neg, sign_identity]
  exact mul_neg_of_pos_of_neg (div_pos (h_pos m ht') (by positivity)) (sub_neg.mpr ht)

theorem exists_ratio_increase (m : ℕ) :
    ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ ratio m t₁ < ratio m t₂ := by
  obtain ⟨t₁, ht₁⟩ := exists_gt (((m : ℝ) + 3) * (m + 2))
  have H : ∀ᶠ t : ℝ in atTop, ratio m t₁ < ratio m t :=
    (tendsto_ratio m).eventually (lt_mem_nhds (ratio_lt_limit m ht₁))
  obtain ⟨t₂, ht₂, hlt⟩ := ((eventually_gt_atTop t₁).and H).exists
  exact ⟨t₁, t₂, lt_trans (by positivity) ht₁, ht₂, hlt⟩

end GaussianTail
