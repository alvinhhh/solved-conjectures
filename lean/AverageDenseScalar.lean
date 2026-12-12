import AverageUpper

noncomputable section
namespace Transport.Average

theorem dense_scalar {η r d m q u ε : ℝ}
    (hη : 0 < η) (hηsmall : η ≤ 1 / 8)
    (hr : 0 < r) (hd : 0 < d) (hm : 0 < m)
    (hscale : r ^ 2 = m * d) (hdense : d ≤ η * r)
    (hqlo : (1 - 2 * η) * r ≤ q) (hqhi : q ≤ (1 - η) * r)
    (hu : u ≤ m * r) (hε : ε ≤ 1) (herror : 7 * η ≤ ε) :
    q ^ 2 + 2 * q * d ≤ r ^ 2 ∧ d < q ∧
      (1 - ε) * u ≤ q ^ 3 / d - q ^ 2 := by
  have hη1 : η < 1 := by linarith
  have ha : 0 ≤ 1 - 2 * η := by linarith
  have hb : 0 ≤ 1 - η := by linarith
  have hq0 : 0 ≤ q := (mul_nonneg ha hr.le).trans hqlo
  have hqr : q ≤ r := hqhi.trans (by nlinarith)
  have hq2 : q ^ 2 ≤ ((1 - η) * r) ^ 2 :=
    pow_le_pow_left₀ hq0 hqhi 2
  have hcross : 2 * q * d ≤ 2 * ((1 - η) * r) * (η * r) := by
    gcongr
  have hbudget : q ^ 2 + 2 * q * d ≤ r ^ 2 := by
    nlinarith only [hq2, hcross, sq_nonneg (η * r)]
  have hqd : d < q := by
    have : 0 < (1 - 3 * η) * r := mul_pos (by linarith) hr
    nlinarith only [hdense, hqlo, this]
  have hcube : (1 - 6 * η) ≤ (1 - 2 * η) ^ 3 := by
    have := mul_nonneg (sq_nonneg η) (show 0 ≤ 3 - 2 * η by linarith)
    nlinarith only [this]
  have hq3 : (1 - 6 * η) * r ^ 3 ≤ q ^ 3 := by
    calc
      (1 - 6 * η) * r ^ 3 ≤ (1 - 2 * η) ^ 3 * r ^ 3 :=
        mul_le_mul_of_nonneg_right hcube (by positivity)
      _ = ((1 - 2 * η) * r) ^ 3 := by ring
      _ ≤ q ^ 3 := pow_le_pow_left₀ (mul_nonneg ha hr.le) hqlo 3
  have hmain : (1 - 6 * η) * m * r ≤ q ^ 3 / d := by
    apply (le_div_iff₀ hd).mpr
    calc
      (1 - 6 * η) * m * r * d = (1 - 6 * η) * r ^ 3 := by
        calc
          _ = (1 - 6 * η) * r * (m * d) := by ring
          _ = _ := by rw [← hscale]; ring
      _ ≤ q ^ 3 := hq3
  have hsmall : q ^ 2 ≤ η * m * r := by
    have hs : q ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hq0 hqr 2
    have ht := mul_le_mul_of_nonneg_left hdense hm.le
    nlinarith only [hs, ht, hscale]
  refine ⟨hbudget, hqd, ?_⟩
  have hcompare : (1 - ε) * u ≤ (1 - ε) * (m * r) :=
    mul_le_mul_of_nonneg_left hu (by linarith)
  have herr := mul_le_mul_of_nonneg_right herror (mul_nonneg hm.le hr.le)
  nlinarith only [hmain, hsmall, hcompare, herr]

end Transport.Average
