import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.SplitIfs

namespace MedialPowers

private theorem sum_powers (A B C d a : ℝ) (n : ℕ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : d ≤ a)
    (ha : A ≤ d) (hb : B ≤ a) (hc : C ≤ a)
    (hs : A + B + C < d + a) (hn : 0 < n) :
    A ^ n + B ^ n + C ^ n < d ^ n + a ^ n := by
  -- Only B and C can exceed d, and their combined excess is at most a - d.
  have cap : max (B - d) 0 + max (C - d) 0 ≤ a - d := by
    simp only [max_def]
    split_ifs <;> linarith
  revert hn
  induction n with
  | zero => exact fun h => (lt_irrefl 0 h).elim
  | succ m ih =>
    intro _
    by_cases hm : 0 < m
    · have prev := ih hm
      simp only [pow_succ]
      rcases (hA.trans ha).eq_or_lt with hd | hd
      · -- When d vanishes, multiply the strict bound by a instead.
        have hp : 0 < a := by linarith only [hd, hs, hA, hB, hC]
        have hzero : d ^ m = 0 := by rw [← hd, zero_pow hm.ne']
        rw [hzero, zero_add] at prev
        rw [hzero, zero_mul, zero_add]
        have h₁ := mul_le_mul_of_nonneg_left (ha.trans hD) (pow_nonneg hA m)
        have h₂ := mul_le_mul_of_nonneg_left hb (pow_nonneg hB m)
        have h₃ := mul_le_mul_of_nonneg_left hc (pow_nonneg hC m)
        have h₄ := mul_lt_mul_of_pos_right prev hp
        linear_combination h₁ + h₂ + h₃ + h₄
      · have excess (t : ℝ) (ht : 0 ≤ t) (hta : t ≤ a) :
            (t - d) * t ^ m ≤ max (t - d) 0 * a ^ m :=
          mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ ht hta m)
            (pow_nonneg ht m) (le_max_right _ _)
        have h₁ := mul_le_mul_of_nonneg_left ha (pow_nonneg hA m)
        have h₂ := excess B hB hb
        have h₃ := excess C hC hc
        have h₄ := mul_le_mul_of_nonneg_right cap (pow_nonneg (hB.trans hb) m)
        have h₅ := mul_lt_mul_of_pos_right prev hd
        linear_combination h₁ + h₂ + h₃ + h₄ + h₅
    · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
      simpa only [hm0, Nat.succ_eq_add_one, zero_add, pow_one] using hs

theorem weighted (A B C d a x y z : ℝ) (n : ℕ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : d ≤ a)
    (ha : A ≤ d) (hb : B ≤ a) (hc : C ≤ a) (hs : A + B + C < d + a)
    (hx : 0 < x) (_hy : 0 < y) (hz : 0 < z) (hn : 0 < n) :
    x * A ^ n + y * B ^ n + z * C ^ n < max x y * d ^ n + max y z * a ^ n := by
  have total := sum_powers A B C d a n hA hB hC hD ha hb hc hs hn
  have h₁ := mul_le_mul_of_nonneg_right (le_max_left x y) (pow_nonneg hA n)
  have h₃ := mul_le_mul_of_nonneg_right (le_max_right y z) (pow_nonneg hC n)
  -- The smaller maximum weights the whole sum. The difference weights one endpoint.
  rcases le_total (max x y) (max y z) with h | h
  · have h₂ := mul_le_mul_of_nonneg_right (le_max_right x y) (pow_nonneg hB n)
    have h₄ := mul_lt_mul_of_pos_left total (hx.trans_le (le_max_left x y))
    have h₅ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC hc n) (sub_nonneg.mpr h)
    linear_combination h₁ + h₂ + h₃ + h₄ + h₅
  · have h₂ := mul_le_mul_of_nonneg_right (le_max_left y z) (pow_nonneg hB n)
    have h₄ := mul_lt_mul_of_pos_left total (hz.trans_le (le_max_right y z))
    have h₅ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA ha n) (sub_nonneg.mpr h)
    linear_combination h₁ + h₂ + h₃ + h₄ + h₅

end MedialPowers
