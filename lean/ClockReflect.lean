import ClockSum
import Mathlib.Algebra.BigOperators.Intervals

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace BernoulliClock
open Finset

/-- Equal differences and equal row sums determine a finite row. -/
theorem row_eq_of_step {n : ℕ} {f g : ℕ → ℚ}
    (ds : ∀ i < n, f (i+1) - f i = g (i+1) - g i)
    (sm : ∑ i ∈ range (n+1), f i = ∑ i ∈ range (n+1), g i)
    {i : ℕ} (hi : i ≤ n) : f i = g i := by
  have hc (j : ℕ) (hj : j ≤ n) : f j - g j = f 0 - g 0 := by
    induction j with
    | zero => rfl
    | succ j ih => linarith [ds j hj, ih (by omega)]
  have hz : (n+1 : ℚ) * (f 0 - g 0) = 0 := by
    have h := sum_congr (s₁ := range (n+1)) rfl
      (fun j hj => hc j (Nat.le_of_lt_succ (mem_range.mp hj)))
    rw [sum_sub_distrib, sm, sub_self, sum_const, card_range, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one] at h
    exact h.symm
  have hh := (mul_eq_zero.mp hz).resolve_left (by positivity)
  exact sub_eq_zero.mp ((hc i hi).trans hh)

theorem raw_reflection (n : ℕ) {j : ℕ} (hj : j ≤ n) :
    raw n (n-j) = (-1 : ℚ)^n * raw n j := by
  induction n generalizing j with
  | zero => simp [raw]
  | succ n ih =>
    refine row_eq_of_step (f := fun i => raw (n+1) (n+1-i))
      (g := fun i => (-1:ℚ)^(n+1)*raw (n+1) i) ?_ ?_ hj
    · intro i hi
      have h := raw_step n (n-i)
      rw [show n-i+1=n+1-i by omega] at h
      rw [show n+1-(i+1)=n-i by omega, ← mul_sub, raw_step, pow_succ]
      linarith [ih (j:=i) (by omega)]
    · rw [← Finset.mul_sum, raw_sum (by omega : 1 ≤ n+1), mul_zero]
      have h := sum_range_reflect (raw (n+1)) (n+1+1)
      rw [Nat.add_sub_cancel, raw_sum (by omega : 1 ≤ n+1)] at h
      exact h

theorem even_reflection (h : ℕ) {j : ℕ} (hj : j ≤ 2*h) :
    raw (2*h) (2*h-j) = raw (2*h) j := by
  rw [raw_reflection _ hj, pow_mul]
  norm_num

theorem odd_reflection (h : ℕ) {j : ℕ} (hj : j ≤ 2*h+1) :
    raw (2*h+1) (2*h+1-j) = -raw (2*h+1) j := by
  rw [raw_reflection _ hj, pow_succ, pow_mul]
  norm_num

theorem odd_left {h : ℕ} (hh : 1 ≤ h) : raw (2*h+1) 0 = 0 := by
  have hr := odd_reflection h (j:=0) (by omega)
  rw [Nat.sub_zero, raw_end (by omega)] at hr
  linarith

#print axioms row_eq_of_step
#print axioms raw_reflection
#print axioms even_reflection
#print axioms odd_reflection
#print axioms odd_left
end BernoulliClock
