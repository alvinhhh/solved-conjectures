import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section
namespace CommitteePeak

/-- Exact hit probabilities for one and two requested points in twelve boxes. -/
def one (n : ℕ) : ℝ := 1 - (11/12 : ℝ)^n
def two (n : ℕ) : ℝ := 1 - 2 * (5/6 : ℝ)^n + (15/22 : ℝ)^n

/-- Tangent bound for a power on the nonnegative axis. -/
theorem tangent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (a + (n : ℝ) * (a-b)) * b^n ≤ a^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ a * ((a + (n : ℝ) * (a-b)) * b^n) := by
        rw [Nat.cast_succ, pow_succ b]
        have hn : 0 ≤ (n : ℝ) + 1 := add_nonneg (Nat.cast_nonneg n) zero_le_one
        linarith only [mul_nonneg (mul_nonneg hn (sq_nonneg (a-b))) (pow_nonneg hb n)]
      _ ≤ _ := by
        rw [pow_succ a (n+1), mul_comm (a^(n+1))]
        exact mul_le_mul_of_nonneg_left ih ha

/-- Once n reaches the odds r/(1-r), the indicated lower bound increases. -/
theorem geometric {c r : ℝ} {j n : ℕ} (hc : 0 ≤ c) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hpos : 0 ≤ 1 - c*r^j) (hstep : r ≤ (j : ℝ)*(1-r)) (hjn : j ≤ n) :
    (1 - c*r^j)^j ≤ (1 - c*r^n)^n := by
  induction n, hjn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hjn ih =>
    have hn : 0 ≤ 1 - c*r^n := by
      exact le_trans hpos (sub_le_sub_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr' hjn) hc) _)
    have hp : 0 ≤ 1 - c*r^(n+1) :=
      le_trans hn (sub_le_sub_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr' (Nat.le_succ n)) hc) _)
    have hnr : r ≤ (n : ℝ)*(1-r) :=
      hstep.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjn) (sub_nonneg.mpr hr'))
    have hcoef : 1 ≤ (1-c*r^(n+1)) + (n : ℝ)*((1-c*r^(n+1))-(1-c*r^n)) := by
      rw [pow_succ]
      linarith only [mul_le_mul_of_nonneg_left hnr (mul_nonneg hc (pow_nonneg hr n))]
    apply ih.trans
    apply le_trans _ (tangent hp hn n)
    exact le_mul_of_one_le_left (pow_nonneg hn n) hcoef

theorem one_min {n : ℕ} (hn : 1 ≤ n) (hne : n ≠ 8) : one 8 ^ 8 < one n ^ n := by
  unfold one
  by_cases h : 11 ≤ n
  · have ht := geometric (c := 1) (r := (11/12 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    simp only [one_mul] at ht
    exact lt_of_lt_of_le (by norm_num) ht
  · have hb : n ≤ 10 := by omega
    interval_cases n <;> first | exact (hne rfl).elim | norm_num

theorem two_min {n : ℕ} (hn : 1 ≤ n) (hne : n ≠ 4) : two 4 ^ 4 < two n ^ n := by
  unfold two
  by_cases h : 8 ≤ n
  · have ht := geometric (c := 2) (r := (5/6 : ℝ)) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    have hb : 0 ≤ 1 - 2*(5/6 : ℝ)^n := by
      have hc := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 5/6)
        (by norm_num : (5/6 : ℝ) ≤ 1) h
      norm_num at hc
      linarith
    apply lt_of_lt_of_le _ (pow_le_pow_left₀ hb (le_add_of_nonneg_right
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 15/22) n)) n)
    exact lt_of_lt_of_le (by norm_num) ht
  · have hb : n ≤ 7 := by omega
    interval_cases n <;> first | exact (hne rfl).elim | norm_num

theorem reversal : one 8 ^ 8 < two 4 ^ 4 := by
  norm_num [one, two]

theorem all_loads {n : ℕ} (hn : 1 ≤ n) : one 8 ^ 8 < two n ^ n := by
  by_cases h : n = 4
  · subst n
    exact reversal
  · exact reversal.trans (two_min hn h)

#print axioms one
#print axioms two
#print axioms tangent
#print axioms geometric
#print axioms one_min
#print axioms two_min
#print axioms reversal
#print axioms all_loads

end CommitteePeak
