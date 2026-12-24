import TriplingBase
import TriplingCapHarm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The prefix capacity inequality for horizons `K ≥ 9`: the slack
`capacity K i - 9/14 * width K i` has nonnegative prefix sums. -/

namespace Tripling.Cap
open Finset

/-- Pointwise slack of the capacity comparison with constant `9/14`. -/
noncomputable def slack (K i : ℕ) : ℝ := capacity K i - 9 / 14 * width K i

theorem width_low {K i : ℕ} (h : 3 * i ≤ K) : width K i = 2 * (i : ℝ) := by
  unfold width
  rw [min_eq_left (by omega)]
  push_cast
  ring

theorem width_high {K i : ℕ} (h : K ≤ 3 * i) (hi : i ≤ K) : width K i = (K : ℝ) - i := by
  unfold width
  rw [min_eq_right (by omega), Nat.cast_sub hi]

theorem slack_low {K i : ℕ} (h : 3 * i ≤ K) (hi : 1 ≤ i) : slack K i = 5 / 7 * (i : ℝ) := by
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  unfold slack capacity
  rw [width_low h]
  field_simp
  ring

theorem slack_high {K i : ℕ} (h : K ≤ 3 * i) (hi : i ≤ K) (hi1 : 1 ≤ i) :
    slack K i = (K : ℝ) ^ 2 / 2 * (1 / (i : ℝ)) - 23 / 14 * K + 8 / 7 * i := by
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi1
  unfold slack capacity
  rw [width_high h hi]
  field_simp
  ring

theorem slack_high_factored {K i : ℕ} (h : K ≤ 3 * i) (hi : i ≤ K) (hi1 : 1 ≤ i) :
    slack K i = ((K : ℝ) - i) * (7 * K - 16 * i) / (14 * i) := by
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi1
  rw [slack_high h hi hi1]
  field_simp
  ring

theorem slack_nonneg {K i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ K) (h : 16 * i ≤ 7 * K) :
    0 ≤ slack K i := by
  rcases Nat.le_total (3 * i) K with h3 | h3
  · rw [slack_low h3 hi1]
    positivity
  · rw [slack_high_factored h3 hi hi1]
    have h1 : (0 : ℝ) ≤ (K : ℝ) - i := sub_nonneg.2 (by exact_mod_cast hi)
    have h2 : (0 : ℝ) ≤ 7 * (K : ℝ) - 16 * i := sub_nonneg.2 (by exact_mod_cast h)
    positivity

theorem slack_nonpos {K i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ K) (h : 7 * K ≤ 16 * i) :
    slack K i ≤ 0 := by
  rw [slack_high_factored (by omega) hi hi1]
  have hi' : (0 : ℝ) < 14 * (i : ℝ) := by
    have : (0 : ℝ) < i := by exact_mod_cast hi1
    positivity
  have h1 : (0 : ℝ) ≤ (K : ℝ) - i := sub_nonneg.2 (by exact_mod_cast hi)
  have h2 : 7 * (K : ℝ) - 16 * i ≤ 0 := sub_nonpos.2 (by exact_mod_cast h)
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1 h2) hi'.le

/-- Closed form on the initial block where the width is `2i`. -/
theorem sum_slack_low (K : ℕ) (n : ℕ) (h : 3 * n ≤ K) :
    ∑ i ∈ Icc 1 n, slack K i = 5 / 14 * (n : ℝ) * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih (by omega), slack_low h (by omega)]
    push_cast
    ring

/-- Closed form beyond `m = ⌊K/3⌋`, in terms of harmonic numbers. -/
theorem sum_slack_high (K m : ℕ) (hm : 3 * m ≤ K) (hm' : K < 3 * m + 3) (n : ℕ) (hmn : m ≤ n)
    (hn : n < K) :
    ∑ i ∈ Icc 1 n, slack K i = 5 / 14 * (m : ℝ) * (m + 1) + (K : ℝ) ^ 2 / 2 * (harm n - harm m)
      - 23 / 14 * K * ((n : ℝ) - m) + 4 / 7 * ((n : ℝ) * (n + 1) - (m : ℝ) * (m + 1)) := by
  induction n, hmn using Nat.le_induction with
  | base =>
    rw [sum_slack_low K m hm]
    ring
  | succ n hmn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih (by omega),
      slack_high (by omega) (by omega) (by omega), harm_succ]
    push_cast
    ring

theorem slack_total0 (t : ℕ) : 0 ≤ ∑ i ∈ Icc 1 (3 * t + 8), slack (3 * t + 9) i := by
  rw [sum_slack_high (3 * t + 9) (t + 3) (by omega) (by omega) (3 * t + 8) (by omega) (by omega)]
  have hL := harm_lower0 t
  have hK : (0 : ℝ) < 7 * (3 * (t : ℝ) + 9) ^ 2 := by positivity
  rw [div_le_iff₀ hK] at hL
  push_cast
  nlinarith [hL]

theorem slack_total1 (t : ℕ) : 0 ≤ ∑ i ∈ Icc 1 (3 * t + 9), slack (3 * t + 10) i := by
  rw [sum_slack_high (3 * t + 10) (t + 3) (by omega) (by omega) (3 * t + 9) (by omega) (by omega)]
  have hL := harm_lower1 t
  have hK : (0 : ℝ) < 7 * (3 * (t : ℝ) + 10) ^ 2 := by positivity
  rw [div_le_iff₀ hK] at hL
  push_cast
  nlinarith [hL]

theorem slack_total2 (t : ℕ) : 0 ≤ ∑ i ∈ Icc 1 (3 * t + 10), slack (3 * t + 11) i := by
  rw [sum_slack_high (3 * t + 11) (t + 3) (by omega) (by omega) (3 * t + 10) (by omega) (by omega)]
  have hL := harm_lower2 t
  have hK : (0 : ℝ) < 7 * (3 * (t : ℝ) + 11) ^ 2 := by positivity
  rw [div_le_iff₀ hK] at hL
  push_cast
  nlinarith [hL]

theorem slack_total (K : ℕ) (hK : 9 ≤ K) : 0 ≤ ∑ i ∈ Icc 1 (K - 1), slack K i := by
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 3 ∧ K = 3 * t + 9 + r :=
    ⟨(K - 9) / 3, (K - 9) % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  · exact slack_total0 t
  · exact slack_total1 t
  · exact slack_total2 t

theorem slack_prefix (K h : ℕ) (hK : 9 ≤ K) (hh : h < K) : 0 ≤ ∑ i ∈ Icc 1 h, slack K i := by
  by_cases hc : 16 * h ≤ 7 * K
  · apply Finset.sum_nonneg
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact slack_nonneg (by omega) (by omega) (by omega)
  · refine (slack_total K hK).trans (Finset.sum_le_sum_of_subset_of_nonpos ?_ ?_)
    · exact Finset.Icc_subset_Icc_right (by omega)
    · intro i hi hni
      rw [Finset.mem_Icc] at hi hni
      exact slack_nonpos (by omega) (by omega) (by omega)

theorem capacity_prefix_large (K h : ℕ) (hK : 9 ≤ K) (hh : h < K) :
    ∑ i ∈ Icc 1 h, weight K i ≤ (7 / 3 : ℝ) * ∑ i ∈ Icc 1 h, capacity K i := by
  have h0 := slack_prefix K h hK hh
  have hw : ∀ i, weight K i = 3 / 2 * width K i := by
    intro i
    unfold weight
    rw [ite_eq_right (by omega)]
  simp only [hw]
  unfold slack at h0
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h0
  rw [← Finset.mul_sum]
  linarith

end Tripling.Cap

#print axioms Tripling.Cap.slack
#print axioms Tripling.Cap.width_low
#print axioms Tripling.Cap.width_high
#print axioms Tripling.Cap.slack_low
#print axioms Tripling.Cap.slack_high
#print axioms Tripling.Cap.slack_high_factored
#print axioms Tripling.Cap.slack_nonneg
#print axioms Tripling.Cap.slack_nonpos
#print axioms Tripling.Cap.sum_slack_low
#print axioms Tripling.Cap.sum_slack_high
#print axioms Tripling.Cap.slack_total0
#print axioms Tripling.Cap.slack_total1
#print axioms Tripling.Cap.slack_total2
#print axioms Tripling.Cap.slack_total
#print axioms Tripling.Cap.slack_prefix
#print axioms Tripling.Cap.capacity_prefix_large
