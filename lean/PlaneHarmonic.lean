import PlaneBase
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite alternating binomial sums for the first two harmonic moments. -/

noncomputable section
namespace SteinerTime
open Finset

private def alt (n j : ℕ) : ℝ :=
  ∑ k ∈ range n, (-1:ℝ)^k * (n.choose (k+1) : ℝ) / ((k:ℝ)+1)^j

private theorem alt_zero (n : ℕ) (hn : 0 < n) : alt n 0 = 1 := by
  have h := add_pow (-1:ℝ) 1 n
  rw [neg_add_cancel, zero_pow hn.ne', sum_range_succ'] at h
  simp only [one_pow, mul_one, pow_succ, mul_neg_one, neg_mul, sum_neg_distrib,
    pow_zero, Nat.choose_zero_right, Nat.cast_one] at h
  simp only [alt, pow_zero, div_one]
  linarith only [h]

private theorem alt_step (n j : ℕ) :
    alt (n+1) (j+1) = alt n (j+1) + alt (n+1) j / ((n:ℝ)+1) := by
  have he :
      (∑ k ∈ range (n+1), (-1:ℝ)^k * (n.choose (k+1) : ℝ) / ((k:ℝ)+1)^(j+1)) =
      alt n (j+1) := by
    rw [sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_div, add_zero]
    rfl
  rw [← he]
  unfold alt
  rw [sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have hc : ((n:ℝ)+1) * (n.choose k : ℝ) =
      ((n+1).choose (k+1) : ℝ) * ((k:ℝ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  conv_lhs => rw [Nat.choose_succ_succ', Nat.cast_add]
  rw [pow_succ]
  field_simp
  linear_combination hc

private theorem H_step (n j : ℕ) :
    harmR (n+1) j = harmR n j + 1/((n:ℝ)+1)^j := by
  simp only [harmR, sum_range_succ]

private theorem alt_one (n : ℕ) : alt n 1 = harmR n 1 := by
  induction n with
  | zero => simp [alt, harmR]
  | succ n ih =>
    rw [alt_step n 0, ih, alt_zero (n+1) (by omega), H_step, pow_one]

private theorem alt_two (n : ℕ) : 2 * alt n 2 = (harmR n 1)^2 + harmR n 2 := by
  induction n with
  | zero => simp [alt, harmR]
  | succ n ih =>
    rw [alt_step n 1, alt_one, H_step n 1, H_step n 2, pow_one]
    rw [show 1/((n:ℝ)+1)^2 = (1/((n:ℝ)+1))^2 by rw [div_pow, one_pow]]
    linear_combination ih

private theorem cubic_choose (k : ℕ) :
    6 * ((k+1).choose 3 : ℝ) = ((k:ℝ)+1)^3 - 3*((k:ℝ)+1)^2 + 2*((k:ℝ)+1) := by
  have h₂ : ((k+1).choose 2 : ℝ) * 2 = ((k:ℝ)+1) * k := by
    have h := Nat.choose_succ_right_eq (k+1) 1
    rw [Nat.choose_one_right, Nat.add_sub_cancel] at h
    exact_mod_cast h
  cases k with
  | zero => norm_num [Nat.choose]
  | succ k =>
    have h₃ : ((k.succ+1).choose 3 : ℝ) * 3 =
        ((k.succ+1).choose 2 : ℝ) * k := by
      have h := Nat.choose_succ_right_eq (k.succ+1) 2
      rw [show k.succ+1 - 2 = k by omega] at h
      exact_mod_cast h
    rw [Nat.cast_succ] at h₂ ⊢
    linear_combination 2*h₃ + (k:ℝ)*h₂

theorem sum_Icc_one (n : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Icc 1 n, f k) = ∑ k ∈ range n, f (k+1) := by
  have hr : range (n+1) = insert 0 (Icc 1 n) := by ext k; simp; omega
  have hs := sum_range_succ' f n
  rw [hr, sum_insert (by simp), add_comm] at hs
  exact add_right_cancel hs

/-- The initial value of three times the finite primitive. -/
theorem harmonic_identity (n : ℕ) (hn : 0 < n) :
    (∑ k ∈ Icc 1 n, (-1:ℝ)^(k+1) * (n.choose k : ℝ) *
      (k.choose 3 : ℝ) * (6 / (k:ℝ)^3)) = center n := by
  have hcenter : center n = alt n 0 - 3 * alt n 1 + 2 * alt n 2 := by
    rw [center, alt_zero n hn, alt_one, alt_two]
    ring
  rw [sum_Icc_one, hcenter]
  unfold alt
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.cast_add_one, pow_succ (-1:ℝ) (k+1), pow_succ (-1:ℝ) k, pow_zero, pow_one]
  field_simp
  linear_combination ((n.choose (k+1) : ℝ)) * cubic_choose k

end SteinerTime

#print axioms SteinerTime.sum_Icc_one
#print axioms SteinerTime.harmonic_identity
