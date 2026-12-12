import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

namespace BernoulliClock
open Finset

private theorem step_bound {n : ℕ} {f : ℕ → ℚ} {D : ℚ}
    (hd : ∀ i, i < n → |f (i+1) - f i| ≤ D)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    |f j - f i| ≤ D * ((j : ℚ) - i) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    calc
      _ ≤ |f (j+1) - f j| + |f j - f i| := abs_sub_le _ _ _
      _ ≤ D + D * ((j : ℚ) - i) :=
        add_le_add (hd j hj) (ih (Nat.le_of_succ_le hj))
      _ = _ := by rw [Nat.cast_succ]; ring

private theorem pair_distance {n k j : ℚ}
    (hk₀ : 0 ≤ k) (hk : k ≤ n) (hj₀ : 0 ≤ j) (hj : j ≤ n) :
    |k - j| + |k - (n - j)| ≤ n := by
  rcases abs_choice (k - j) with a | a <;>
    rcases abs_choice (k - (n - j)) with b | b <;> linarith

/-- A zero mean and a uniform bound on consecutive differences control every entry. -/
theorem mean_bound {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℚ)
    (hs : ∑ k ∈ Finset.range (n+1), f k = 0) {M : ℚ} (hM : 0 ≤ M)
    (hd : ∀ i, i < n → |f (i+1) - f i| ≤ 2 * M / (n:ℚ))
    (k : ℕ) (hk : k ≤ n) : |f k| ≤ M := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  let d (j : ℕ) := |f k - f j|
  have hdist (j : ℕ) (hj : j ≤ n) :
      d j ≤ 2 * M / (n : ℚ) * |(k : ℚ) - j| := by
    unfold d
    rcases le_total j k with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h : (j : ℚ) ≤ k))]
      exact step_bound hd h hk
    · rw [abs_sub_comm (f k), abs_sub_comm (k : ℚ),
        abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h : (k : ℚ) ≤ j))]
      exact step_bound hd h hj
  have hmean : (n + 1 : ℚ) * |f k| ≤ ∑ j ∈ range (n+1), d j := by
    have h := abs_sum_le_sum_abs (fun j => f k - f j) (range (n+1))
    rw [sum_sub_distrib, hs, sub_zero, sum_const, card_range, nsmul_eq_mul,
      Nat.cast_succ, abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ n + 1)] at h
    exact h
  -- Reflection pairs each distance with one on the opposite side of the midpoint.
  have hpair (j : ℕ) (hj : j ≤ n) : d j + d (n-j) ≤ 2 * M := by
    refine (add_le_add (hdist j hj) (hdist (n-j) (Nat.sub_le _ _))).trans ?_
    rw [← mul_add, Nat.cast_sub hj]
    calc
      _ ≤ 2 * M / (n : ℚ) * n :=
        mul_le_mul_of_nonneg_left
          (pair_distance (Nat.cast_nonneg _) (Nat.cast_le.mpr hk)
            (Nat.cast_nonneg _) (Nat.cast_le.mpr hj)) (by positivity)
      _ = _ := div_mul_cancel₀ _ hn'.ne'
  have hsum := sum_le_sum (s := range (n+1))
    (fun j hj => hpair j (Nat.lt_succ_iff.mp (mem_range.mp hj)))
  have hreflect : ∑ j ∈ range (n+1), d (n-j) = ∑ j ∈ range (n+1), d j :=
    sum_range_reflect d (n+1)
  rw [sum_add_distrib, hreflect, sum_const, card_range, nsmul_eq_mul, Nat.cast_succ] at hsum
  apply (mul_le_mul_iff_right₀ (by positivity : (0 : ℚ) < n + 1)).mp
  linarith only [hmean, hsum]

#print axioms mean_bound
end BernoulliClock
