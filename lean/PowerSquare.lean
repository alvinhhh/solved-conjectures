import PowerPotential

noncomputable section
namespace RationalPower.Balance

private theorem diagonal_square {φ N t : ℝ} (hp : 1 < φ)
    (he : φ ^ 2 = φ + 1) :
    c φ * t ^ 2 + t * (N - t) - 3 / 2 * t ^ 2 ≤ φ / 14 * N ^ 2 := by
  have h₁ : φ * (φ - 1) = 1 := by nlinarith only [he]
  have h₂ : φ * (φ - 1) ^ 2 = φ - 1 := by
    calc
      φ * (φ - 1) ^ 2 = (φ * (φ - 1)) * (φ - 1) := by ring
      _ = φ - 1 := by rw [h₁]; ring
  have hφ : 0 ≤ φ / 14 := by linarith only [hp]
  have hs := mul_nonneg hφ (sq_nonneg (N - 7 * (φ - 1) * t))
  have hid : φ / 14 * (N - 7 * (φ - 1) * t) ^ 2 =
      φ / 14 * N ^ 2 - (c φ * t ^ 2 + t * (N - t) - 3 / 2 * t ^ 2) := by
    calc
      φ / 14 * (N - 7 * (φ - 1) * t) ^ 2 =
          φ / 14 * N ^ 2 - (φ * (φ - 1)) * (N * t) +
            7 / 2 * (φ * (φ - 1) ^ 2) * t ^ 2 := by ring
      _ = _ := by rw [h₁, h₂]; unfold c; ring
  linarith only [hs, hid]

private theorem boundary_square {φ N t : ℝ} (hp : 1 < φ)
    (he : φ ^ 2 = φ + 1) :
    c φ * (N / 3) ^ 2 + t * (N - N / 3) - 3 / 2 * t ^ 2 ≤
      φ / 14 * N ^ 2 := by
  have hlo := (golden_bounds hp he).1
  have hc : 0 ≤ φ / 14 - (c φ / 9 + 2 / 27) := by
    unfold c
    linarith only [hlo]
  have hn := mul_nonneg hc (sq_nonneg N)
  have hs := sq_nonneg (t - 2 * N / 9)
  have hid : c φ * (N / 3) ^ 2 + t * (N - N / 3) - 3 / 2 * t ^ 2 =
      (c φ / 9 + 2 / 27) * N ^ 2 - 3 / 2 * (t - 2 * N / 9) ^ 2 := by ring
  nlinarith only [hn, hs, hid]

theorem final_square {φ N D t : ℝ} (hp : 1 < φ) (he : φ ^ 2 = φ + 1)
    (_ht : 0 ≤ t) (htd : t ≤ D) (hD : 3 * D ≤ N) :
    c φ * D ^ 2 + t * (N - D) - 3 / 2 * t ^ 2 ≤ φ / 14 * N ^ 2 := by
  have hhi := (golden_bounds hp he).2
  have hc : 0 ≤ c φ := by unfold c; linarith only [hhi]
  have hDN : D ≤ N / 3 := by linarith only [hD]
  have htN : t ≤ N / 3 := le_trans htd hDN
  by_cases hh : c φ * (D + t) ≤ t
  · have hg := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr htd)
      (sub_nonpos.mpr hh)
    have hid :
        (c φ * D ^ 2 + t * (N - D) - 3 / 2 * t ^ 2) -
          (c φ * t ^ 2 + t * (N - t) - 3 / 2 * t ^ 2) =
        (D - t) * (c φ * (D + t) - t) := by ring
    linarith only [hg, hid, diagonal_square (N := N) (t := t) hp he]
  · have hlt : t < c φ * (D + t) := lt_of_not_ge hh
    have hmono := mul_le_mul_of_nonneg_left
      (show D + t ≤ D + N / 3 by linarith only [htN]) hc
    have hsign : 0 ≤ c φ * (D + N / 3) - t := by linarith only [hlt, hmono]
    have hg := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hDN) hsign
    have hid :
        (c φ * D ^ 2 + t * (N - D) - 3 / 2 * t ^ 2) -
          (c φ * (N / 3) ^ 2 + t * (N - N / 3) - 3 / 2 * t ^ 2) =
        (D - N / 3) * (c φ * (D + N / 3) - t) := by ring
    linarith only [hg, hid, boundary_square (N := N) (t := t) hp he]

theorem large_square {φ N A H : ℝ} (hp : 1 < φ) (he : φ ^ 2 = φ + 1)
    (_hH : 0 ≤ H) (hA : H ≤ A) (hb : 3 * A ≤ 2 * N) :
    (2 - φ) * (H * (N - H) + (A - H) ^ 2 / 2) ≤ φ / 14 * N ^ 2 := by
  obtain ⟨hlo, hhi⟩ := golden_bounds hp he
  have hcoeff : 0 ≤ 2 - φ := by linarith only [hhi]
  have hAN : A ≤ 2 * N / 3 := by linarith only [hb]
  have hs := mul_nonneg
    (show 0 ≤ 2 * N / 3 - A by linarith only [hAN])
    (show 0 ≤ 2 * N / 3 + A - 2 * H by linarith only [hA, hAN])
  have hsq : (A - H) ^ 2 ≤ (2 * N / 3 - H) ^ 2 := by nlinarith only [hs]
  have hmono := mul_nonneg hcoeff
    (show 0 ≤ ((2 * N / 3 - H) ^ 2 - (A - H) ^ 2) / 2 by
      linarith only [hsq])
  have hc : 0 ≤ φ / 14 - 5 * (2 - φ) / 18 := by linarith only [hlo]
  have hn := mul_nonneg hc (sq_nonneg N)
  have hsqH := mul_nonneg
    (show 0 ≤ (2 - φ) / 2 by linarith only [hcoeff]) (sq_nonneg (H - N / 3))
  have hid : (2 - φ) * (H * (N - H) + (2 * N / 3 - H) ^ 2 / 2) =
      5 * (2 - φ) / 18 * N ^ 2 - (2 - φ) / 2 * (H - N / 3) ^ 2 := by ring
  nlinarith only [hmono, hn, hsqH, hid]

end RationalPower.Balance
end
