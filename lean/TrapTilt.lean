import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RootGame

theorem tilt (z : ℝ) (hz : 3 / 500 ≤ z) (hu : z ≤ 1 / 8) :
    let d := 1 + z
    let U := (134 / 375 : ℝ) * d * (2 - z)
    let b := (1 - (134 / 375 : ℝ) * (2 - z)) / d
    let w := 1 / 3 - b
    let e := max 0 ((1 / 10 - z) / 200)
    let m := 1 + 4 * z
    0 < b ∧ b < 1 / 3 ∧ 0 < w ∧ 0 ≤ e ∧ e ≤ 2 * z * w ∧
    m * (1 - m / 3 + 2 * e) ≤ U ∧
    (1 - 2 * w * (1 - 2 * z) - 2 * e)^2 ≤ 4 * b * U := by
  let d := 1 + z
  let U := (134 / 375 : ℝ) * d * (2 - z)
  let b := (1 - (134 / 375 : ℝ) * (2 - z)) / d
  let w := 1 / 3 - b
  let e := max 0 ((1 / 10 - z) / 200)
  let m := 1 + 4 * z
  change 0 < b ∧ b < 1 / 3 ∧ 0 < w ∧ 0 ≤ e ∧ e ≤ 2 * z * w ∧
    m * (1 - m / 3 + 2 * e) ≤ U ∧
    (1 - 2 * w * (1 - 2 * z) - 2 * e)^2 ≤ 4 * b * U
  have hz0 : 0 ≤ z := by linarith
  have hd : 0 < d := by dsimp only [d]; linarith
  have hden : 1 + z ≠ 0 := ne_of_gt hd
  have hbprod : d * b = (107 + 134 * z) / 375 := by
    dsimp only [b]
    field_simp [hd.ne']
    ring
  have hwprod : d * w = (6 - 3 * z) / 125 := by
    calc
      d * w = d / 3 - d * b := by dsimp only [w]; ring
      _ = (6 - 3 * z) / 125 := by rw [hbprod]; dsimp only [d]; ring
  have hbpos : 0 < b := by
    apply (mul_pos_iff_of_pos_left hd).mp
    rw [hbprod]
    positivity
  have hwpos : 0 < w := by
    apply (mul_pos_iff_of_pos_left hd).mp
    rw [hwprod]
    linarith
  have hblt : b < 1 / 3 := by dsimp only [w] at hwpos; linarith
  have he0 : 0 ≤ e := le_max_left _ _
  have hscale : 0 < (9000000 : ℝ) * d ^ 2 := by positivity
  suffices e ≤ 2 * z * w ∧ m * (1 - m / 3 + 2 * e) ≤ U ∧
      (1 - 2 * w * (1 - 2 * z) - 2 * e)^2 ≤ 4 * b * U by
    exact ⟨hbpos, hblt, hwpos, he0, this⟩
  by_cases hlow : z ≤ 1 / 10
  · have he : e = (1 / 10 - z) / 200 := by
      apply max_eq_right
      exact div_nonneg (sub_nonneg.mpr hlow) (by norm_num)
    have hegap : 3000 * d * (2 * z * w - e) =
        -129 * z ^ 2 + (603 / 2) * z - 3 / 2 := by
      rw [he]
      dsimp only [w, b, d]
      field_simp [hden]
      ring
    have heub : e ≤ 2 * z * w := by
      have hzsq : z ^ 2 ≤ z / 10 := by
        nlinarith [mul_nonneg hz0 (sub_nonneg.mpr hlow)]
      have hnonneg : 0 ≤ 3000 * d * (2 * z * w - e) := by
        nlinarith only [hegap, hzsq, hz]
      have := (mul_nonneg_iff_of_pos_left (show 0 < 3000 * d by positivity)).mp hnonneg
      linarith
    have hm : 3000 * (U - m * (1 - m / 3 + 2 * e)) =
        15048 * z ^ 2 - 2910 * z + 141 := by
      rw [he]
      dsimp only [U, m, d]
      ring
    have hmub : m * (1 - m / 3 + 2 * e) ≤ U := by
      nlinarith only [hm, sq_nonneg (30096 * z - 2910)]
    let y := z - 1 / 20
    have hyl : -(1 / 20 : ℝ) ≤ y := by dsimp only [y]; linarith
    have hyu : y ≤ 1 / 20 := by dsimp only [y]; linarith
    have hysq : y ^ 2 ≤ 1 / 400 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hyu) (show 0 ≤ 1 / 20 + y by linarith)]
    have hbr : 0 ≤ -4663300 * y ^ 2 - 2669736 * y + 8175321 / 10 := by
      nlinarith only [hysq, hyu]
    have hp := mul_nonneg hbr (sq_nonneg y)
    have hf : 9000000 * d ^ 2 *
        (4 * b * U - (1 - 2 * w * (1 - 2 * z) - 2 * e) ^ 2) =
        (-4663300 * y ^ 2 - 2669736 * y + 8175321 / 10) * y ^ 2 +
          162729 / 50 * y + 1514619 / 8000 := by
      rw [he]
      dsimp only [b, U, w, d, y]
      field_simp [hden]
      ring
    have hnonneg : 0 ≤ 9000000 * d ^ 2 *
        (4 * b * U - (1 - 2 * w * (1 - 2 * z) - 2 * e) ^ 2) := by
      nlinarith only [hf, hp, hyl]
    have := (mul_nonneg_iff_of_pos_left hscale).mp hnonneg
    exact ⟨heub, hmub, by linarith⟩
  · have he : e = 0 := by
      apply max_eq_left
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
    have heub : e ≤ 2 * z * w := by rw [he]; positivity
    have hm : 3000 * (U - m * (1 - m / 3 + 2 * e)) =
        14928 * z ^ 2 - 2928 * z + 144 := by
      rw [he]
      dsimp only [U, m, d]
      ring
    have hmub : m * (1 - m / 3 + 2 * e) ≤ U := by
      nlinarith only [hm, sq_nonneg (29856 * z - 2928)]
    let y := z - 1 / 10
    have hyl : 0 ≤ y := by dsimp only [y]; linarith
    have hyu : y ≤ 1 / 40 := by dsimp only [y]; linarith
    have hysq : y ^ 2 ≤ 1 / 1600 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hyu) (show 0 ≤ 1 / 40 + y by linarith)]
    have hbr : 0 ≤ -4679680 * y ^ 2 - 3399680 * y + 3873984 / 5 := by
      nlinarith only [hysq, hyu]
    have hp := mul_nonneg hbr (sq_nonneg y)
    have hf : 9000000 * d ^ 2 *
        (4 * b * U - (1 - 2 * w * (1 - 2 * z) - 2 * e) ^ 2) =
        (-4679680 * y ^ 2 - 3399680 * y + 3873984 / 5) * y ^ 2 +
          6650176 / 25 * y + 254128 / 125 := by
      rw [he]
      dsimp only [b, U, w, d, y]
      field_simp [hden]
      ring
    have hnonneg : 0 ≤ 9000000 * d ^ 2 *
        (4 * b * U - (1 - 2 * w * (1 - 2 * z) - 2 * e) ^ 2) := by
      nlinarith only [hf, hp, hyl]
    have := (mul_nonneg_iff_of_pos_left hscale).mp hnonneg
    exact ⟨heub, hmub, by linarith⟩


end RootGame
