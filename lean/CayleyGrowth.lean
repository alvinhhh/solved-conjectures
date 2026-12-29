import CayleyWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section
namespace CayleyAvoid
open Finset

private def term (j : ℕ) : ℝ :=
  coeff true j / j.factorial * (3 / 4 : ℝ) ^ j

private theorem weight_nonneg (j : ℕ) : 0 ≤ coeff true j / (j.factorial : ℝ) := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  by_cases h : 2 ≤ j <;> norm_num [coeff, h]

private theorem term_nonneg (j : ℕ) : 0 ≤ term j :=
  mul_nonneg (weight_nonneg j) (by positivity)

private theorem term_ratio (j : ℕ) (hj : 3 ≤ j) :
    term (j + 1) ≤ 3 / 16 * term j := by
  have heavy_coeff (m : ℕ) (hm : 2 ≤ m) : coeff true m = 2 / 3 := by
    simp [coeff, hm]
  have hc : coeff true (j + 1) = coeff true j := by
    rw [heavy_coeff (j + 1) (by omega), heavy_coeff j (by omega)]
  have hfour : (4 : ℝ) ≤ ↑(j + 1) := by exact_mod_cast Nat.succ_le_succ hj
  have hmul : (↑(j + 1) : ℝ) * term (j + 1) = 3 / 4 * term j := by
    have hj' : (0 : ℝ) < ↑(j + 1) := by positivity
    have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
    unfold term
    rw [hc, Nat.factorial_succ j, Nat.cast_mul, pow_succ]
    field_simp
  linarith only [hmul, mul_le_mul_of_nonneg_right hfour (term_nonneg (j + 1))]

private theorem sum_term_le (n : ℕ) : (∑ i ∈ range n, term (i + 1)) ≤ 1 := by
  -- After the first two terms, 4/3 of the next term covers the entire tail.
  have bound (k : ℕ) :
      (∑ i ∈ range (k + 2), term (i + 1)) + 4 / 3 * term (k + 3) ≤ 1 := by
    induction k with
    | zero =>
      rw [sum_range_succ _ 1, sum_range_one]
      norm_num [term, coeff, Nat.factorial]
    | succ k ih =>
      change (∑ i ∈ range ((k + 2) + 1), term (i + 1)) + 4 / 3 * term ((k + 3) + 1) ≤ 1
      rw [sum_range_succ]
      linarith only [ih, term_ratio (k + 3) (by omega), term_nonneg (k + 3)]
  match n with
  | 0 => simp
  | 1 =>
    rw [sum_range_one]
    norm_num [term, coeff, Nat.factorial]
  | k + 2 => exact le_trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3) (term_nonneg (k + 3)))) (bound k)

theorem normalized_le (n : ℕ) : normalized true n ≤ (4/3 : ℝ)^n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n = 0
    · rw [hn, normalized_zero, pow_zero]
    rw [normalized_step true n (Nat.pos_of_ne_zero hn)]
    calc
      _ ≤ (∑ i ∈ range n, term (i + 1)) * (4 / 3 : ℝ) ^ n := by
        rw [sum_mul]
        refine sum_le_sum fun i hi => ?_
        have hij : i + 1 ≤ n := mem_range.mp hi
        have hp : (4 / 3 : ℝ) ^ n =
            (4 / 3 : ℝ) ^ (n - (i + 1)) * (4 / 3 : ℝ) ^ (i + 1) := by
          rw [← pow_add, Nat.sub_add_cancel hij]
        have hz : (3 / 4 : ℝ) ^ (i + 1) * (4 / 3 : ℝ) ^ n =
            (4 / 3 : ℝ) ^ (n - (i + 1)) := by
          rw [hp, mul_left_comm, ← mul_pow]
          norm_num
        rw [term, mul_assoc, hz]
        exact mul_le_mul_of_nonneg_left (ih (n - (i + 1)) (by omega))
          (weight_nonneg (i + 1))
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (sum_term_le n)

end CayleyAvoid
