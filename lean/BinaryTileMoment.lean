import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Basic

/-! Integer fourth-moment bound for the differences of a 32-point set.
The finite set s indexes the nonzero differences and k is half the
ordered multiplicity. -/

namespace BinaryTile

theorem adjacent_squares (k : ℕ) : 5*k ≤ k*k+6 := by
  by_cases h : 5 ≤ k
  · exact le_trans (Nat.mul_le_mul_right k h) (Nat.le_add_right _ _)
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl <;> decide

variable {I : Type} {s : Finset I} {k : I → ℕ} {a b w p : ℕ}

theorem fourth_moment (one : ∑ x ∈ s, k x = 496)
    (two : ∑ x ∈ s, k x * k x = 1216 + 48*b) :
    1264 ≤ 6*s.card + 48*b := by
  have t := Finset.sum_le_sum (s := s) (fun x _ => adjacent_squares (k x))
  rw [← Finset.mul_sum,one,Finset.sum_add_distrib,two,Finset.sum_const,
    Nat.nsmul_eq_mul] at t
  omega

theorem small_weight (one : ∑ x ∈ s, k x = 496)
    (two : ∑ x ∈ s, k x * k x = 1216 + 48*b)
    (cuts : b ≤ 2) (energy : w + 4*a = 112)
    (avoid : s.card + w + a ≤ 255) : w ≤ 40 := by
  have h := fourth_moment one two
  omega

theorem period_count_small (lower : 32 ≤ w) (upper : w ≤ 40)
    (energy : w + 4*a = 112) (pairs : w*w + 8192 = 256*w + 32*p) :
    w = 32 ∧ p = 32 := by
  have e : w = 32 ∨ w = 36 ∨ w = 40 := by omega
  rcases e with rfl|rfl|rfl <;> omega

theorem moment_and_period (one : ∑ x ∈ s, k x = 496)
    (two : ∑ x ∈ s, k x * k x = 1216 + 48*b)
    (cuts : b ≤ 2) (energy : w + 4*a = 112)
    (avoid : s.card + w + a ≤ 255) (lower : 32 ≤ w)
    (pairs : w*w + 8192 = 256*w + 32*p) : w = 32 ∧ p = 32 :=
  period_count_small lower (small_weight one two cuts energy avoid) energy pairs


end BinaryTile
