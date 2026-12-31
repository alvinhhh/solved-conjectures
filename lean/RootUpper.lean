import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace RootUpper

theorem upper (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c)
    (hu : 1 ≤ b) (he : a^2 = b^2 - 1) (hf : c^2 = b^2 + 1) :
    1 / b < 4 / 3 * (c^3 - 2*b^3 + a^3) ∧
    4 / 3 * (c^3 - 2*b^3 + a^3) < c - a := by
  let s := a + c
  let d := c - a
  have hsd : s * d = 2 := by
    dsimp [s, d]
    linear_combination hf - he
  have hsum : s^2 + d^2 = 4*b^2 := by
    dsimp [s, d]
    linear_combination 2 * he + 2 * hf
  have hd : s * (2*b-s) * (2*b+s) = 2*d := by
    linear_combination d * hsd - s * hsum
  have hone : s^2 * (2*b-s) * (2*b+s) = 4 := by
    linear_combination (s*d+2) * hsd - s^2 * hsum
  have hne : 2*b-s ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_mul] at hone
    norm_num at hone
  have hsq : 0 < (2*b-s)^2 := sq_pos_of_ne_zero hne
  have hcb : b < c := by
    by_contra! h
    linarith only [hf, mul_nonneg (sub_nonneg.mpr h) (add_pos hb hc).le]
  have hsb : 0 < s-b := by
    dsimp [s]
    linarith only [ha, hcb]
  have hs2 : 2*b^2 ≤ s^2 := by
    dsimp [s]
    linarith only [he, hf, mul_nonneg ha hc.le]
  have hq : 0 < 3*s^2 + 4*b*s - 8*b^2 := by
    linarith only [hs2, mul_pos hb hsb, sq_nonneg b]
  have hu' : 4 / 3 * (c^3 - 2*b^3 + a^3) =
      2 / 3 * (2*b-s) * (s^2 + 2*b*s - 2*b^2) := by
    dsimp [s]
    linear_combination 2 * (a+c) * he + 2 * (a+c) * hf
  rw [hu']
  constructor
  · apply (div_lt_iff₀ hb).2
    linarith only [hone, mul_pos hsq hq]
  · change _ < d
    have hp : 0 < s + 4*b := by linarith only [hsb, hu]
    linarith only [hd, mul_pos hsq hp]

end RootUpper
