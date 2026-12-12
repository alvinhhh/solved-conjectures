import ClockGreatest

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace BernoulliClock
open Finset

/-- Closed form of the degree-n Bernstein coefficient of the ordinary Bₙ. -/
theorem raw_binomial {n k : ℕ} (hk : k ≤ n) :
    raw n k = ∑ j ∈ range (k+1), (k.choose j:ℚ) * bernoulli (n-j) := by
  induction k generalizing n with
  | zero => simp [raw_zero]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have e := raw_step n k
      rw [ih (show k ≤ n+1 by omega), ih (show k ≤ n by omega)] at e
      rw [sum_range_succ' _ (k+1)]
      simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib,
        Nat.succ_sub_succ_eq_sub, Nat.choose_zero_right, Nat.cast_one, one_mul,
        Nat.sub_zero]
      have h : (∑ j ∈ range (k+1), (k.choose (j+1):ℚ) * bernoulli (n-j)) +
          bernoulli (n+1) =
          ∑ j ∈ range (k+1), (k.choose j:ℚ) * bernoulli (n+1-j) := by
        have a := sum_range_succ' (fun j => (k.choose j:ℚ) * bernoulli (n+1-j)) (k+1)
        rw [sum_range_succ _ (k+1)] at a
        simpa only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
          Nat.succ_sub_succ_eq_sub, Nat.choose_eq_zero_of_lt (show k < k+1 by omega),
          Nat.cast_zero, zero_mul, add_zero] using a.symm
      linarith

theorem threshold_formula {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (hw : PeakAt n k) :
    threshold n = (n.factorial : ℝ) /
      ((∑ j ∈ range (k+1), (k.choose j:ℚ) * bernoulli (n-j) : ℚ) : ℝ) := by
  rw [threshold, ← raw_binomial hk, ((raw_table hn).2.2 k hk).2.mpr hw]

#print axioms raw_binomial
#print axioms threshold_formula
end BernoulliClock
