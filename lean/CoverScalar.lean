import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CoverIndex

theorem correction {a b s t : ℚ}
    (ha : 0 < a) (hab : a ≤ b) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hp : (1 + a) * (1 + b) ≤ 2)
    (hl : s / (1 + s) ≤ a)
    (hg : (1 - b) * t ≤ b - b ^ 2 / 2) :
    s ^ 2 / (1 + s) * t < a * b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have ha_add : 0 ≤ 1 + a := by linarith
  have hquad : a ^ 2 + 2 * a ≤ 1 := by
    have h := mul_nonneg (sub_nonneg.mpr hab) ha_add
    nlinarith [h]
  have ha7 : 7 * a < 3 := by
    nlinarith [sq_nonneg (a - 3 / 7)]
  have hma : 0 < 1 - a := by linarith
  have hmb : 0 < 1 - b := by
    have h := mul_pos ha hb
    nlinarith [h]
  have hgap : 0 ≤ 1 - a - b - a * b := by nlinarith
  have hs_bound : (1 - a) * s ≤ a := by
    have hden : 0 < 1 + s := by linarith
    have h := (div_le_iff₀ hden).mp hl
    nlinarith [h]
  have ht_bound : 4 * a * t ≤ b * (1 + 3 * a) := by
    have hscaled := mul_le_mul_of_nonneg_left hg (show 0 ≤ 4 * a by positivity)
    have hnonneg := mul_nonneg (le_of_lt hb) hgap
    have hproduct : (1 - b) * (4 * a * t - b * (1 + 3 * a)) ≤ 0 := by
      nlinarith only [hscaled, hnonneg]
    by_contra h
    have hpos : 0 < (1 - b) * (4 * a * t - b * (1 + 3 * a)) :=
      mul_pos hmb (sub_pos.mpr (lt_of_not_ge h))
    linarith
  have hst : s * t < b := by
    have hscaled :=
      mul_le_mul_of_nonneg_right hs_bound (show 0 ≤ 4 * t by positivity)
    have hstrict := mul_pos hb (show 0 < 3 - 7 * a by linarith)
    have hmul : 4 * (1 - a) * (s * t) < 4 * (1 - a) * b := by
      nlinarith only [hscaled, ht_bound, hstrict]
    by_contra h
    have hnonneg : 0 ≤ 4 * (1 - a) * (s * t - b) :=
      mul_nonneg (show 0 ≤ 4 * (1 - a) by positivity)
        (sub_nonneg.mpr (le_of_not_gt h))
    nlinarith only [hmul, hnonneg]
  have hsq : s ^ 2 / (1 + s) ≤ a * s := by
    calc
      s ^ 2 / (1 + s) = (s / (1 + s)) * s := by ring
      _ ≤ a * s := mul_le_mul_of_nonneg_right hl hs
  calc
    s ^ 2 / (1 + s) * t ≤ (a * s) * t :=
      mul_le_mul_of_nonneg_right hsq ht
    _ = a * (s * t) := by ring
    _ < a * b := mul_lt_mul_of_pos_left hst ha

end CoverIndex
