import PowerPotential

namespace RationalPower.Balance

private lemma small_entrance {φ : ℝ} (he : φ ^ 2 = φ + 1)
    (hu : φ < 161804 / 100000) (x y : ℝ) :
    0 ≤ W φ x y - (3 / 2 * y ^ 2 - 1 / 2 * (2 * y - x) ^ 2) + J φ x y := by
  -- Reduce the coefficients of the square modulo φ² = φ + 1.
  let K := 33 / 2 - 10 * φ
  have hk : 0 ≤ K := by dsimp [K]; linarith only [hu]
  have hxx : 1 / 2 - d φ * φ = K := by
    dsimp [d, K]
    linarith only [he]
  have hxy : 2 * c φ - 2 + d φ * kappa φ = -2 * K * φ := by
    dsimp [c, d, kappa, K]
    linarith only [he]
  have hyy : c φ + 1 / 2 = K * φ ^ 2 := by
    rw [he]
    dsimp [c, K]
    linarith only [he]
  calc
    0 ≤ K * (x - φ * y) ^ 2 := mul_nonneg hk (sq_nonneg _)
    _ = (1 / 2 - d φ * φ) * x ^ 2 + (2 * c φ - 2 + d φ * kappa φ) * (x * y) +
        (c φ + 1 / 2) * y ^ 2 := by rw [hxx, hxy, hyy]; ring
    _ = _ := by unfold W J; ring

private lemma small_cap {φ : ℝ} (hl : 161803 / 100000 < φ)
    (hu : φ < 161804 / 100000) (x y : ℝ) :
    0 ≤ W φ x y - (3 / 2 * y ^ 2 - 1 / 2 * (2 * y - x) ^ 2) + 13 / 500 * x ^ 2 := by
  let U := 1 / 2 + c φ
  let V := 2 - 2 * c φ
  have hU : 8368 / 10000 < U := by dsimp [U, c]; linarith only [hu]
  have hV : V ≤ 13264 / 10000 := by dsimp [V, c]; linarith only [hu]
  have hV' : 0 ≤ 13264 / 10000 + V := by dsimp [V, c]; linarith only [hl]
  have hm : 0 ≤ 4 * U * (263 / 500) - V ^ 2 := by
    linarith only [hU, mul_nonneg (sub_nonneg.mpr hV) hV']
  have cert : 4 * U *
      (W φ x y - (3 / 2 * y ^ 2 - 1 / 2 * (2 * y - x) ^ 2) + 13 / 500 * x ^ 2) =
      (2 * U * y - V * x) ^ 2 + (4 * U * (263 / 500) - V ^ 2) * x ^ 2 := by
    dsimp [W, U, V]
    ring
  by_contra! h
  have hneg := mul_neg_of_pos_of_neg (show 0 < 4 * U by linarith only [hU]) h
  rw [cert] at hneg
  exact (not_lt_of_ge (add_nonneg (sq_nonneg _) (mul_nonneg hm (sq_nonneg x)))) hneg

theorem stage_small {φ x y : ℝ} (hp : 1 < φ) (he : φ ^ 2 = φ + 1)
    (hy : 0 < y) (hyx : y ≤ x) (hs : x ≤ φ * y) :
    G x y + R φ (x + y) y ≤ B φ x y + W φ x y := by
  obtain ⟨hl, hu⟩ := golden_bounds hp he
  have hd : 0 ≤ d φ := by unfold d; linarith only [hu]
  have hR : R φ (x + y) y = 0 := by
    unfold R
    apply max_eq_left
    unfold L
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hd (by linarith only [hy, hyx]))
      (by unfold kappa; linarith only [hs])
  have hpos : pos (2 * y - x) = 2 * y - x := by
    unfold pos
    apply max_eq_right
    have hφ : φ ≤ 2 := by linarith only [hu]
    linarith only [hs, mul_le_mul_of_nonneg_right hφ hy.le]
  rw [hR, add_zero, G, hpos]
  apply sub_le_iff_le_add.mp
  unfold B
  refine le_trans (le_min ?_ ?_) (le_max_right _ _)
  · linarith only [small_entrance he hu x y]
  · linarith only [small_cap hl hu x y]

end RationalPower.Balance
