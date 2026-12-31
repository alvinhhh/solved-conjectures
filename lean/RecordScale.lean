import RecordLocation

/-! Uniform bounds on the scale and on both completed squares. -/
noncomputable section
open Finset
namespace ForestPeak

theorem harm_third {k : ℕ} (hk : 4 ≤ k) : 3*harm k ≤ (k : ℝ) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [harm, sum_range_succ, d]
  | succ k hk ih =>
    have h : d k ≤ 1/3 := by
      have he := d_decr (by omega : 1 ≤ k)
      norm_num [d] at he ⊢
      exact he
    rw [show harm (k+1) = harm k + d k from sum_range_succ _ _, Nat.cast_succ]
    linarith

theorem left_quarter {k : ℕ} (hk : 4 ≤ k) :
    (k : ℝ)^2 ≤ 4*leftThreshold k := by
  have ht : (4 : ℝ) ≤ k := by exact_mod_cast hk
  unfold leftThreshold
  linarith only [mul_le_mul_of_nonneg_left (harm_third hk)
    (show 0 ≤ 2*(k : ℝ)+1 by positivity), mul_nonneg (sub_nonneg.mpr ht) (Nat.cast_nonneg k)]

theorem mode_scale {n j : ℕ} {s : ℝ} (h : IsMode n j) (hs : 1 ≤ s) (e : s^2 = n) :
    (j : ℝ) ≤ 4*s := by
  by_cases hk : 4 ≤ j-1
  · have hj : ((j-1 : ℕ) : ℝ) ≤ 2*s := by
      by_contra! he
      have ht := mul_pos (sub_pos.mpr he) (show 0 < ((j-1 : ℕ) : ℝ)+2*s by linarith)
      linarith only [ht, left_quarter hk, (mode_interval h).1, e]
    rw [Nat.cast_sub h.1, Nat.cast_one] at hj
    linarith
  have ht : (j : ℝ) ≤ 4 := by exact_mod_cast (by omega : j ≤ 4)
  linarith

theorem mode_ratio {n j : ℕ} {s : ℝ} (h : IsMode n j) (hs : 1 ≤ s) (e : s^2 = n) :
    (j : ℝ)*((j : ℝ)+1)*(n : ℝ)⁻¹ ≤ 20 := by
  have hn : 0 < (n : ℝ) := by
    rw [← e]
    exact pow_pos (by linarith) _
  rw [← div_eq_mul_inv, div_le_iff₀ hn]
  have h₁ := mode_scale h hs e
  have h₂ : (j : ℝ)+1 ≤ 5*s := by linarith
  linarith only [mul_le_mul h₁ h₂ (by positivity) (by linarith), e]

theorem left_square {n j : ℕ} {s : ℝ} (h : IsMode n j) (e : s^2 = n) :
    s*((j : ℝ)-1-harm (j-1)-s) ≤ harm (j-1)+(harm (j-1))^2 := by
  have hl := (mode_interval h).1
  rw [leftThreshold, Nat.cast_sub h.1, Nat.cast_one] at hl
  linarith only [hl, e, sq_nonneg ((j : ℝ)-1-harm (j-1)-s), harm_nonneg (j-1),
    sq_nonneg (harm (j-1))]

theorem loss_nonneg (n j : ℕ) : 0 ≤ loss (n : ℝ)⁻¹ j := by
  have hb := harm_nonneg j
  unfold loss
  positivity

theorem right_square {n j : ℕ} {s : ℝ} (h : IsMode n j) (hs : 1 ≤ s) (e : s^2 = n) :
    s*(s-j+harm j) ≤ loss (n : ℝ)⁻¹ j := by
  rcases le_total (s-j+harm j) 0 with ht | ht
  · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) ht).trans (loss_nonneg n j)
  have hr := (mode_interval h).2
  unfold rightThreshold at hr
  have hn : 0 ≤ (j : ℝ)-harm j := by linarith [Nat.cast_nonneg (α := ℝ) j, harm_half j]
  linarith only [e, hr, mul_nonneg hn ht, sq_nonneg (harm j)]

theorem loss_lower (n j : ℕ) :
    2+3*harm (j-1)+2*(harm (j-1))^2 ≤ 2*loss (n : ℝ)⁻¹ j := by
  have h₁ := harm_mono (by omega : j-1 ≤ j)
  have h₂ := mul_self_le_mul_self (harm_nonneg (j-1)) h₁
  have hb := harm_nonneg j
  unfold loss
  linarith only [h₁, h₂, hb, sq_nonneg (harm j),
    show 0 ≤ (2+3*harm j)*((j : ℝ)*((j : ℝ)+1)*(n : ℝ)⁻¹) by positivity]

end ForestPeak
