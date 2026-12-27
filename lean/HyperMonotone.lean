import HyperBase
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A real-parameter hypergeometric sum is monotone on its relevant interval.
The proof uses first-step recurrences, even at nonintegral parameters. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
namespace HyperMean
open Finset

private def term (n x : ℝ) (i t : ℕ) : ℝ :=
  (i.choose t : ℝ) * fall x t * fall (n-x) (i-t)

private theorem expand_zero (n x : ℝ) (i : ℕ) :
    term n x (i+1) 0 = (n-x) * term (n-1) x i 0 := by
  simp only [term, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, fall, one_mul]
  rw [show n - 1 - x = n - x - 1 by ring]

private theorem expand_step (n x : ℝ) (i t : ℕ) :
    term n x (i+1) (t+1) = x * term (n-1) (x-1) i t +
      (n-x) * term (n-1) x i (t+1) := by
  have aux : (i.choose (t+1) : ℝ) * fall (n-x) (i-t) =
      (n-x) * ((i.choose (t+1) : ℝ) * fall (n-1-x) (i-(t+1))) := by
    by_cases h : t < i
    · rw [show i-t = i-(t+1)+1 by omega, fall, show n-x-1 = n-1-x by ring]
      ring
    · rw [Nat.choose_eq_zero_of_lt (show i < t+1 by omega)]
      simp
  simp only [term, Nat.choose_succ_succ', Nat.cast_add, Nat.add_sub_add_right,
    show n - 1 - (x-1) = n-x by ring, fall]
  linear_combination (x * fall (x-1) t) * aux

theorem raw_zero (n x : ℝ) (i : ℕ) : raw n x i 0 = fall (n-x) i := by
  simp [raw, fall]

theorem raw_first (n x : ℝ) (i j : ℕ) :
    raw n x (i+1) (j+1) = x * raw (n-1) (x-1) i j +
      (n-x) * raw (n-1) x i (j+1) := by
  change (∑ t ∈ range (j+1+1), term n x (i+1) t) =
    x * (∑ t ∈ range (j+1), term (n-1) (x-1) i t) +
    (n-x) * (∑ t ∈ range (j+1+1), term (n-1) x i t)
  rw [sum_range_succ' (term n x (i+1)), sum_range_succ' (term (n-1) x i)]
  simp only [expand_step, expand_zero, sum_add_distrib, ← mul_sum]
  ring

private theorem fall_nonneg (x : ℝ) (i : ℕ) (h : i ≤ x) : 0 ≤ fall x i := by
  induction i generalizing x with
  | zero => simp [fall]
  | succ i ih =>
    rw [fall]
    rw [Nat.cast_succ] at h
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    exact mul_nonneg (by linarith) (ih (x-1) (by linarith))

private theorem fall_mono (x y : ℝ) (i : ℕ) (h : i ≤ x) (hxy : x ≤ y) :
    fall x i ≤ fall y i := by
  induction i generalizing x y with
  | zero => simp [fall]
  | succ i ih =>
    rw [fall,fall]
    rw [Nat.cast_succ] at h
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    exact mul_le_mul hxy (ih (x-1) (y-1) (by linarith) (by linarith))
      (fall_nonneg _ _ (by linarith)) (by linarith)

private theorem raw_base (n x : ℝ) (j : ℕ) : raw n x 0 j = 1 := by
  rw [raw, sum_range_succ']
  simp [Nat.choose_zero_succ, fall]

/-- Giving one more mark and allowing one more hit can only increase the lower sum. -/
theorem raw_shift (n x : ℝ) (i j : ℕ)
    (hx : (j : ℝ) + 1 ≤ x) (hn : i ≤ n-x) :
    raw n (x-1) i j ≤ raw n x i (j+1) := by
  induction i generalizing n x j with
  | zero => rw [raw_base,raw_base]
  | succ i ih =>
    rw [Nat.cast_succ] at hn
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h₁ := mul_le_mul_of_nonneg_left (ih (n-1) x j hx (by linarith))
      (show 0 ≤ n-x by linarith)
    rw [raw_first n x i j]
    cases j with
    | zero =>
      rw [raw_zero] at h₁
      rw [raw_zero, fall, raw_zero]
      rw [show n-1-(x-1) = n-x by ring] at h₁ ⊢
      rw [show n-(x-1)-1 = n-x by ring]
      have h₂ := mul_nonneg (show 0 ≤ x-1 by linarith)
        (fall_nonneg (n-x) i (by linarith))
      linarith only [h₁,h₂]
    | succ j =>
      rw [Nat.cast_succ] at hx
      have h₂ := mul_le_mul_of_nonneg_left (ih (n-1) (x-1) j (by linarith) (by linarith))
        (show 0 ≤ x-1 by linarith)
      rw [raw_first n (x-1) i j]
      linarith only [h₁,h₂]

theorem raw_antitone (n x y : ℝ) (i j : ℕ)
    (hx : j ≤ x) (hxy : x ≤ y) (hn : i ≤ n-y) :
    raw n y i j ≤ raw n x i j := by
  induction i generalizing n x y j with
  | zero => rw [raw_base,raw_base]
  | succ i ih =>
    cases j with
    | zero =>
      rw [raw_zero, raw_zero]
      exact fall_mono _ _ _ hn (by linarith)
    | succ j =>
      rw [Nat.cast_succ] at hn hx
      have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have h₁ := mul_le_mul_of_nonneg_left (ih (n-1) (x-1) (y-1) j
        (by linarith) (by linarith) (by linarith)) (show 0 ≤ x by linarith)
      have h₂ := mul_le_mul_of_nonneg_left (ih (n-1) x y (j+1)
        (by rw [Nat.cast_succ]; exact hx) hxy (by linarith)) (show 0 ≤ n-x by linarith)
      have h₃ := mul_le_mul_of_nonneg_left (raw_shift (n-1) y i j
        (by linarith) (by linarith)) (sub_nonneg.mpr hxy)
      rw [raw_first, raw_first n x]
      linarith only [h₁,h₂,h₃]

#print axioms raw_zero
#print axioms raw_first
#print axioms raw_shift
#print axioms raw_antitone
end HyperMean
