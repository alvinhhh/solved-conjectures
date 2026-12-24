import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rational lower bounds for the harmonic block `1/(t+4) + ... + 1/(3t+8+r)`, `r = 0,1,2`,
proved by the tripling induction `t → t+1`. -/

namespace Tripling.Cap
open Finset

/-- Harmonic numbers. -/
noncomputable def harm (n : ℕ) : ℝ := ∑ i ∈ Icc 1 n, (1 : ℝ) / (i : ℝ)

theorem harm_succ (n : ℕ) : harm (n + 1) = harm n + 1 / ((n : ℝ) + 1) := by
  unfold harm
  rw [Finset.sum_Icc_succ_top (by omega)]
  push_cast
  rfl

theorem harm_step0 (x : ℝ) (hx : 0 ≤ x) :
    (69 * (x + 1) ^ 2 + 372 * (x + 1) + 501) / (7 * (3 * (x + 1) + 9) ^ 2) ≤
      (69 * x ^ 2 + 372 * x + 501) / (7 * (3 * x + 9) ^ 2)
        + 1 / (3 * x + 9) + 1 / (3 * x + 10) + 1 / (3 * x + 11) - 1 / (x + 4) := by
  rw [← sub_nonneg]
  have h : (69 * x ^ 2 + 372 * x + 501) / (7 * (3 * x + 9) ^ 2)
        + 1 / (3 * x + 9) + 1 / (3 * x + 10) + 1 / (3 * x + 11) - 1 / (x + 4)
        - (69 * (x + 1) ^ 2 + 372 * (x + 1) + 501) / (7 * (3 * (x + 1) + 9) ^ 2)
      = (216 * x ^ 4 + 3132 * x ^ 3 + 17172 * x ^ 2 + 42228 * x + 39312) /
        (7 * (3 * x + 9) ^ 2 * (3 * x + 12) ^ 2 * (3 * x + 10) * (3 * x + 11) * (x + 4)) := by
    field_simp
    ring
  rw [h]
  positivity

theorem harm_step1 (x : ℝ) (hx : 0 ≤ x) :
    (69 * (x + 1) ^ 2 + 439 * (x + 1) + 696) / (7 * (3 * (x + 1) + 10) ^ 2) ≤
      (69 * x ^ 2 + 439 * x + 696) / (7 * (3 * x + 10) ^ 2)
        + 1 / (3 * x + 10) + 1 / (3 * x + 11) + 1 / (3 * x + 12) - 1 / (x + 4) := by
  rw [← sub_nonneg]
  have h : (69 * x ^ 2 + 439 * x + 696) / (7 * (3 * x + 10) ^ 2)
        + 1 / (3 * x + 10) + 1 / (3 * x + 11) + 1 / (3 * x + 12) - 1 / (x + 4)
        - (69 * (x + 1) ^ 2 + 439 * (x + 1) + 696) / (7 * (3 * (x + 1) + 10) ^ 2)
      = (270 * x ^ 4 + 3996 * x ^ 3 + 22026 * x ^ 2 + 53576 * x + 48512) /
        (7 * (3 * x + 10) ^ 2 * (3 * x + 13) ^ 2 * (3 * x + 11) * (3 * x + 12) * (x + 4)) := by
    field_simp
    ring
  rw [h]
  positivity

theorem harm_step2 (x : ℝ) (hx : 0 ≤ x) :
    (69 * (x + 1) ^ 2 + 506 * (x + 1) + 927) / (7 * (3 * (x + 1) + 11) ^ 2) ≤
      (69 * x ^ 2 + 506 * x + 927) / (7 * (3 * x + 11) ^ 2)
        + 1 / (3 * x + 11) + 1 / (3 * x + 12) + 1 / (3 * x + 13) - 1 / (x + 4) := by
  rw [← sub_nonneg]
  have h : (69 * x ^ 2 + 506 * x + 927) / (7 * (3 * x + 11) ^ 2)
        + 1 / (3 * x + 11) + 1 / (3 * x + 12) + 1 / (3 * x + 13) - 1 / (x + 4)
        - (69 * (x + 1) ^ 2 + 506 * (x + 1) + 927) / (7 * (3 * (x + 1) + 11) ^ 2)
      = (270 * x ^ 4 + 4644 * x ^ 3 + 29802 * x ^ 2 + 84568 * x + 89536) /
        (7 * (3 * x + 11) ^ 2 * (3 * x + 14) ^ 2 * (3 * x + 12) * (3 * x + 13) * (x + 4)) := by
    field_simp
    ring
  rw [h]
  positivity

theorem harm_lower0 (t : ℕ) :
    (69 * (t : ℝ) ^ 2 + 372 * t + 501) / (7 * (3 * (t : ℝ) + 9) ^ 2) ≤
      harm (3 * t + 8) - harm (t + 3) := by
  induction t with
  | zero =>
    norm_num [harm, Finset.sum_Icc_succ_top]
  | succ n ih =>
    have e1 : harm (3 * (n + 1) + 8) = harm (3 * n + 8) + 1 / (3 * (n : ℝ) + 9)
        + 1 / (3 * (n : ℝ) + 10) + 1 / (3 * (n : ℝ) + 11) := by
      rw [show 3 * (n + 1) + 8 = 3 * n + 8 + 1 + 1 + 1 by ring, harm_succ, harm_succ, harm_succ]
      push_cast
      ring
    have e2 : harm (n + 1 + 3) = harm (n + 3) + 1 / ((n : ℝ) + 4) := by
      rw [show n + 1 + 3 = n + 3 + 1 by ring, harm_succ]
      push_cast
      ring
    have key := harm_step0 (n : ℝ) (Nat.cast_nonneg n)
    rw [e1, e2]
    push_cast
    linarith

theorem harm_lower1 (t : ℕ) :
    (69 * (t : ℝ) ^ 2 + 439 * t + 696) / (7 * (3 * (t : ℝ) + 10) ^ 2) ≤
      harm (3 * t + 9) - harm (t + 3) := by
  induction t with
  | zero =>
    norm_num [harm, Finset.sum_Icc_succ_top]
  | succ n ih =>
    have e1 : harm (3 * (n + 1) + 9) = harm (3 * n + 9) + 1 / (3 * (n : ℝ) + 10)
        + 1 / (3 * (n : ℝ) + 11) + 1 / (3 * (n : ℝ) + 12) := by
      rw [show 3 * (n + 1) + 9 = 3 * n + 9 + 1 + 1 + 1 by ring, harm_succ, harm_succ, harm_succ]
      push_cast
      ring
    have e2 : harm (n + 1 + 3) = harm (n + 3) + 1 / ((n : ℝ) + 4) := by
      rw [show n + 1 + 3 = n + 3 + 1 by ring, harm_succ]
      push_cast
      ring
    have key := harm_step1 (n : ℝ) (Nat.cast_nonneg n)
    rw [e1, e2]
    push_cast
    linarith

theorem harm_lower2 (t : ℕ) :
    (69 * (t : ℝ) ^ 2 + 506 * t + 927) / (7 * (3 * (t : ℝ) + 11) ^ 2) ≤
      harm (3 * t + 10) - harm (t + 3) := by
  induction t with
  | zero =>
    norm_num [harm, Finset.sum_Icc_succ_top]
  | succ n ih =>
    have e1 : harm (3 * (n + 1) + 10) = harm (3 * n + 10) + 1 / (3 * (n : ℝ) + 11)
        + 1 / (3 * (n : ℝ) + 12) + 1 / (3 * (n : ℝ) + 13) := by
      rw [show 3 * (n + 1) + 10 = 3 * n + 10 + 1 + 1 + 1 by ring, harm_succ, harm_succ, harm_succ]
      push_cast
      ring
    have e2 : harm (n + 1 + 3) = harm (n + 3) + 1 / ((n : ℝ) + 4) := by
      rw [show n + 1 + 3 = n + 3 + 1 by ring, harm_succ]
      push_cast
      ring
    have key := harm_step2 (n : ℝ) (Nat.cast_nonneg n)
    rw [e1, e2]
    push_cast
    linarith

end Tripling.Cap

#print axioms Tripling.Cap.harm
#print axioms Tripling.Cap.harm_succ
#print axioms Tripling.Cap.harm_step0
#print axioms Tripling.Cap.harm_step1
#print axioms Tripling.Cap.harm_step2
#print axioms Tripling.Cap.harm_lower0
#print axioms Tripling.Cap.harm_lower1
#print axioms Tripling.Cap.harm_lower2
