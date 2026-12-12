import PowerPotential

namespace RationalPower.Balance

private theorem large_expansion {φ : ℝ} (he : φ ^ 2 = φ + 1) (x y : ℝ) :
    W φ x y - G x y - L φ (x + y) y =
      (1 / 2 - d φ) * (x - φ * y) ^ 2 - pos (x - 2 * y) ^ 2 / 2 := by
  have hsq : pos (2 * y - x) ^ 2 = (x - 2 * y) ^ 2 - pos (x - 2 * y) ^ 2 := by
    unfold pos
    rcases le_total x (2 * y) with h | h
    · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]
      ring
  unfold W G L c d kappa
  rw [hsq]
  calc
    _ = (1 / 2 - (26 - 16 * φ)) * (x - φ * y) ^ 2 - pos (x - 2 * y) ^ 2 / 2 +
        (16 * x * y - (16 * φ + 13 / 2) * y ^ 2) * (φ ^ 2 - (φ + 1)) := by ring
    _ = _ := by rw [he, sub_self, mul_zero, add_zero]

private theorem large_reserve {φ x y : ℝ} (hd : 0 ≤ d φ) (hy : 0 ≤ φ * y)
    (hs : φ * y ≤ x) :
    d φ * (x - φ * y) * (x - φ * y - y) ≤ R φ x y := by
  rcases le_total (x - φ * y - y) 0 with h | h
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hd (sub_nonneg.mpr hs)) h) (le_max_left _ _)
  · calc
      _ ≤ d φ * x * (x - φ * y - y) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_self _ hy) hd) h
      _ = L φ x y := by unfold L kappa; ring
      _ ≤ R φ x y := le_max_right _ _

/-- The stage inequality when the larger argument is at least φ times the smaller. -/
theorem stage_large {φ x y : ℝ} (hp : 1 < φ) (he : φ ^ 2 = φ + 1)
    (hy : 0 < y) (hyx : y ≤ x) (hs : φ * y ≤ x) :
    G x y + R φ (x + y) y ≤ B φ x y + W φ x y := by
  obtain ⟨hl, hu⟩ := golden_bounds hp he
  have hd : 0 ≤ d φ := by unfold d; linarith only [hu]
  have ha := sub_nonneg.mpr hs
  have hr : R φ (x + y) y = L φ (x + y) y := by
    unfold R
    apply max_eq_right
    unfold L kappa
    exact mul_nonneg (mul_nonneg hd (add_nonneg (hy.le.trans hyx) hy.le))
      (by linarith only [hs])
  have hgap : 0 ≤ R φ x y +
      ((1 / 2 - d φ) * (x - φ * y) ^ 2 - pos (x - 2 * y) ^ 2 / 2) := by
    unfold pos
    rcases le_total (x - 2 * y) 0 with h | h
    · rw [max_eq_left h, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero]
      exact add_nonneg (le_max_left _ _)
        (mul_nonneg (by unfold d; linarith only [hl]) (sq_nonneg _))
    · rw [max_eq_right h]
      have hφ : 0 ≤ 2 - φ := by linarith only [hu]
      have hm : 0 ≤ (2 - φ) / 2 - d φ := by unfold d; linarith only [hl]
      have ht := large_reserve hd (mul_nonneg (le_trans zero_le_one hp.le) hy.le) hs
      calc
        0 ≤ (R φ x y - d φ * (x - φ * y) * (x - φ * y - y)) +
            ((2 - φ) / 2 - d φ) * ((x - φ * y) * y) +
            (2 - φ) * y * (x - 2 * y) / 2 :=
          add_nonneg (add_nonneg (sub_nonneg.mpr ht) (mul_nonneg hm (mul_nonneg ha hy.le)))
            (div_nonneg (mul_nonneg (mul_nonneg hφ hy.le) h) (by norm_num))
        _ = _ := by ring
  rw [hr]
  have hb : R φ x y ≤ B φ x y := le_max_left _ _
  linarith only [hgap, hb, large_expansion he x y]

end RationalPower.Balance
