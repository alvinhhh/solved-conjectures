import Mathlib.Algebra.Order.BigOperators.Group.Finset
import CayleyWeights
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.Basic

set_option autoImplicit false
noncomputable section
namespace CayleyAvoid
open Finset
open scoped Classical

theorem twice_one : normalized false 1 = 1 := by
  rw [normalized_step false 1 (by decide), sum_range_one]
  norm_num [coeff, normalized_zero]

theorem twice_step (n : ℕ) :
    normalized false (n+2) = normalized false (n+1) + normalized false n / 2 := by
  rw [normalized_step false (n+2) (by omega), sum_range_succ', sum_range_succ']
  have hz (i : ℕ) : coeff false (i+1+1+1) = 0 := by
    simp [coeff, show ¬ i+1+1+1 ≤ 2 by omega]
  simp only [hz, zero_div, zero_mul, sum_const_zero, zero_add]
  norm_num [coeff, Nat.factorial]
  ring

theorem twice_bound (n : ℕ) :
    normalized false n ≤ ((avoidSecond n).card : ℝ) / n.factorial := by
  have hf : (0 : ℝ) ≤ n.factorial := Nat.cast_nonneg _
  apply div_le_div_of_nonneg_right _ hf
  unfold total avoidSecond
  rw [natCast_card_filter]
  refine sum_le_sum fun f _ => ?_
  by_cases h : Twice f.val
  · simp [score, h, twice_avoids h]
  · simp [score, h]
    split <;> norm_num

end CayleyAvoid
