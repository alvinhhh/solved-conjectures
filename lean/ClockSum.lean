import ClockExpansion

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace BernoulliClock
open Finset Polynomial

theorem raw_end {n : ℕ} (hn : 2 ≤ n) : raw n n = raw n 0 := by
  have h := congrArg (Polynomial.eval (1 : ℚ)) (expansion n)
  rw [eval_finsetSum, bernoulli_eval_one] at h
  rw [raw_zero, bernoulli_eq_bernoulli'_of_ne_one (by omega : n ≠ 1)]
  simpa [bernsteinPolynomial.eval_at_1, mul_ite] using h

theorem raw_sum {n : ℕ} (hn : 1 ≤ n) : ∑ k ∈ range (n+1), raw n k = 0 := by
  have h := raw_end (n := n+1) (by omega)
  simpa only [raw, range_zero, sum_empty, add_zero, add_eq_left] using h

theorem scaled_sum {n : ℕ} (hn : 1 ≤ n) : ∑ k ∈ range (n+1), scaled n k = 0 := by
  simp only [scaled, ← Finset.sum_div, ← Finset.mul_sum, raw_sum hn, mul_zero, zero_div]

theorem scaled_step (n k : ℕ) :
    scaled (n+1) (k+1) - scaled (n+1) k = 2 / (n+1:ℚ) * scaled n k := by
  unfold scaled
  rw [← sub_div, ← mul_sub, raw_step, pow_succ, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ, div_mul_div_comm]
  ring

theorem weight_sum {n : ℕ} (hn : 1 ≤ n) : ∑ k ∈ range (n+1), weight n k = 1 := by
  simp only [weight, ← Finset.sum_div, sum_sub_distrib, scaled_sum hn, sub_zero, sum_const,
    card_range, nsmul_eq_mul, mul_one, Nat.cast_succ]
  exact div_self (by positivity)

theorem representation (n : ℕ) :
    (∑ k ∈ range (n+1), C (weight n k) * beta n k) =
      1 - C ((2:ℚ)^n / n.factorial) * Polynomial.bernoulli n := by
  calc
    _ = ∑ k ∈ range (n+1), (bernsteinPolynomial ℚ n k -
          C ((2:ℚ)^n / n.factorial) * (C (raw n k) * bernsteinPolynomial ℚ n k)) := by
      apply Finset.sum_congr rfl
      intro k _
      have h : weight n k * (n+1 : ℚ) = 1 - (2^n / (n.factorial:ℚ)) * raw n k := by
        rw [weight, div_mul_cancel₀ _ (by positivity), scaled, div_mul_eq_mul_div]
      rw [beta, ← mul_assoc, ← map_mul, h, map_sub, map_one, map_mul, sub_mul, one_mul,
        mul_assoc]
    _ = _ := by rw [sum_sub_distrib, bernsteinPolynomial.sum, ← Finset.mul_sum, expansion]

#print axioms raw_end
#print axioms raw_sum
#print axioms scaled_sum
#print axioms scaled_step
#print axioms weight_sum
#print axioms representation
end BernoulliClock
