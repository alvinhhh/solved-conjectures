import CayleyAverage
import CayleyGrowth
import CayleyTwice
import CayleyReversal

/-! The count comparison concerns all packed words, summed over all alphabet sizes. -/

set_option autoImplicit false
namespace CayleyAvoid

theorem avoid_first_upper (n : ℕ) :
    ((avoidFirst n).card : ℝ) / n.factorial ≤ 2 ^ 1058 * (4 / 3 : ℝ) ^ n := by
  calc
    _ ≤ 2 ^ 1058 * total true n / n.factorial :=
      div_le_div_of_nonneg_right (upper_total n) (Nat.cast_nonneg _)
    _ = 2 ^ 1058 * normalized true n := mul_div_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (normalized_le n) (by positivity)

theorem avoid_second_lower (n : ℕ) :
    11 / 15 * (15 / 11 : ℝ) ^ n ≤ ((avoidSecond n).card : ℝ) / n.factorial :=
  (CayleyReversal.lower_bound (normalized false) (normalized_zero false) twice_one
    twice_step n).trans (twice_bound n)

/-- The smaller maximum gives strictly fewer avoiders at every length from 33888 on. -/
theorem strict_reversal (n : ℕ) (hn : 33888 ≤ n) :
    (avoidFirst n).card < (avoidSecond n).card :=
  CayleyReversal.reversal_of_bounds n _ _ hn (avoid_first_upper n) (avoid_second_lower n)

end CayleyAvoid
