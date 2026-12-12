import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CriticalDirection

-- Factorial quotients let the kernel check the coefficients without
-- evaluating the recursive Pascal triangle definition repeatedly.
private def binom (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0

private theorem binom_eq (n k : ℕ) : binom n k = n.choose k := by
  unfold binom
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹k ≤ n›).symm
  · exact (Nat.choose_eq_zero_of_lt (lt_of_not_ge ‹¬ k ≤ n›)).symm

-- Expand the positive and negative parts separately after multiplying by z^62.
private def posCoeff (k : ℕ) : ℕ :=
  110 * binom 114 k + 6270 * binom 94 k + 7040 * binom 93 k +
  7680 * binom 83 k + 16770 * binom 62 k

private def negCoeff (k : ℕ) : ℕ :=
  1980 * binom 104 k + 14190 * binom 82 k + 1920 * binom 73 k + 19780 * binom 72 k

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
private theorem coeff_le : ∀ k : Fin 115, negCoeff k ≤ posCoeff k := by
  decide +kernel

private theorem expand (z : ℝ) (n : ℕ) (hn : n < 115) :
    ∑ k ∈ Finset.range 115, (binom n k : ℝ) * (z-1)^k = z^n := by
  calc
    _ = ∑ k ∈ Finset.range (n+1), (binom n k : ℝ) * (z-1)^k := by
      symm
      apply Finset.sum_subset (Finset.range_mono hn)
      intro k _ hk
      have h : n < k := lt_of_not_ge (mt Finset.mem_range_succ_iff.mpr hk)
      rw [binom_eq, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul]
    _ = (z-1+1)^n := by
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro k _
      rw [one_pow, mul_one, binom_eq, mul_comm]
    _ = z^n := by rw [sub_add_cancel]

theorem polynomial_pos {z : ℝ} (hz : 1 < z) :
    0 < 110*z^52 - 1980*z^42 + 6270*z^32 + 7040*z^31 + 7680*z^21 -
      14190*z^20 - 1920*z^11 - 19780*z^10 + 16770 := by
  have hu := sub_pos.mpr hz
  have h : ∑ k ∈ Finset.range 115, (negCoeff k : ℝ) * (z-1)^k <
      ∑ k ∈ Finset.range 115, (posCoeff k : ℝ) * (z-1)^k := by
    apply Finset.sum_lt_sum
    · intro k hk
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (coeff_le ⟨k, Finset.mem_range.mp hk⟩)) (pow_pos hu k).le
    · refine ⟨2, Finset.mem_range.mpr (by decide), ?_⟩
      exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (by decide +kernel)) (pow_pos hu 2)
  simp only [negCoeff, posCoeff, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_mul,
    mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  simp (disch := decide) only [expand] at h
  apply pos_of_mul_pos_right _ (pow_pos (zero_lt_one.trans hz) 62).le
  linarith only [h]

#print axioms polynomial_pos

end CriticalDirection
