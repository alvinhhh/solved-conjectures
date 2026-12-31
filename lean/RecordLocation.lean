import RecordModes
import RecordDifferences

/-! Two rational inequalities at every mode, without size restrictions.
The error term grows quadratically in the harmonic sum for k comparable to √n. -/
noncomputable section
namespace ForestPeak

def leftThreshold (k : ℕ) : ℝ :=
  (k : ℝ)^2 - (2*(k : ℝ)+1)*harm k

def rightThreshold (n k : ℕ) : ℝ :=
  (k : ℝ)^2 - 2*(k : ℝ)*harm k + loss (n : ℝ)⁻¹ k

theorem row_step {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    forestRow n (k+1) - forestRow n k = weight n k*slope (n : ℝ)⁻¹ k := by
  unfold forestRow slope
  rw [weight_succ, norm_extracted hk hkn.le, norm_extracted (by omega : 1 ≤ k+1) hkn]
  ring

theorem difference_interval {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    ∃ z : ℝ, 0 < z ∧
      ((n : ℝ)-rightThreshold n k)*z ≤ forestRow n (k+1) - forestRow n k ∧
      forestRow n (k+1) - forestRow n k ≤ ((n : ℝ)-leftThreshold k)*z := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp := inv_pos.mpr hn
  have he : ((k : ℝ)+1)*(n : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hn, one_mul]
    exact_mod_cast (by omega : k+1 ≤ n)
  obtain ⟨c, hc, hl, hr⟩ := slope_bounds hk hp.le he
  have e₁ : center (n : ℝ)⁻¹ k - (n : ℝ)⁻¹*loss (n : ℝ)⁻¹ k =
      ((n : ℝ) - rightThreshold n k)*(n : ℝ)⁻¹ := by
    unfold center rightThreshold
    linarith only [mul_inv_cancel₀ hn.ne']
  have e₂ : center (n : ℝ)⁻¹ k + (n : ℝ)⁻¹*harm k =
      ((n : ℝ) - leftThreshold k)*(n : ℝ)⁻¹ := by
    unfold center leftThreshold
    linarith only [mul_inv_cancel₀ hn.ne']
  rw [e₁] at hl
  rw [e₂] at hr
  rw [row_step hk hkn]
  have hw := weight_pos (by omega : 0 < n) hkn.le
  refine ⟨(n : ℝ)⁻¹*c*weight n k, mul_pos (mul_pos hp hc) hw, ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hl hw.le]
  linarith only [mul_le_mul_of_nonneg_left hr hw.le]

theorem right_edge {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) ≤ rightThreshold n n := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have e : (n : ℝ)*((n : ℝ)+1)*(n : ℝ)⁻¹ = (n : ℝ)+1 := by
    rw [mul_right_comm, mul_inv_cancel₀ hp.ne', one_mul]
  unfold rightThreshold loss
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left (harm_half n) hp.le, hp,
    harm_nonneg n, sq_nonneg (harm n), mul_nonneg hp.le (harm_nonneg n)]

theorem mode_interval {n j : ℕ} (h : IsMode n j) :
    leftThreshold (j-1) ≤ (n : ℝ) ∧ (n : ℝ) ≤ rightThreshold n j := by
  obtain ⟨hj, hjn, hm⟩ := h
  constructor
  · by_cases e : j = 1
    · subst j
      simp [leftThreshold, harm]
    obtain ⟨z, hz, _, hu⟩ := difference_interval (by omega : 1 ≤ j-1) (by omega : j-1 < n)
    rw [Nat.sub_add_cancel hj] at hu
    by_contra! hc
    linarith only [mul_pos (sub_pos.mpr hc) hz, hu,
      hm (j-1) (by omega) (by omega)]
  rcases hjn.eq_or_lt with e | hlt
  · subst j
    exact right_edge hj
  obtain ⟨z, hz, hl, _⟩ := difference_interval hj hlt
  by_contra! hc
  linarith only [mul_pos (sub_pos.mpr hc) hz, hl, hm (j+1) (by omega) hlt]

end ForestPeak
