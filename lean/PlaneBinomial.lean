import PlaneBase
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Finite transforms of the binomial basis and bounds on their kernels. -/

noncomputable section
namespace SteinerTime
open Finset

def kernel (n h : ℕ) (t : ℝ) : ℝ :=
  (n.choose h : ℝ) * Real.exp (-t)^h * (1 - Real.exp (-t))^(n-h)

/-- The finite transform is valid even when h exceeds the number of points. -/
theorem choose_transform (n h : ℕ) (x : ℝ) :
    (∑ k ∈ range (n+1), (n.choose k : ℝ) * x^k * (k.choose h : ℝ)) =
      (n.choose h : ℝ) * x^h * (1+x)^(n-h) := by
  by_cases hn : h ≤ n
  · have hz : (∑ k ∈ range h, (n.choose k : ℝ) * x^k * (k.choose h : ℝ)) = 0 := by
      exact sum_eq_zero fun k hk => by simp [Nat.choose_eq_zero_of_lt (mem_range.mp hk)]
    rw [show n+1 = h + (n-h+1) by omega, sum_range_add, hz, zero_add,
      add_comm (1 : ℝ) x, add_pow, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hc : (n.choose (h+j) : ℝ) * ((h+j).choose h : ℝ) =
        (n.choose h : ℝ) * ((n-h).choose j : ℝ) := by
      exact_mod_cast (show n.choose (h+j) * (h+j).choose h = n.choose h * (n-h).choose j by
        rw [Nat.choose_mul (Nat.le_add_right h j), Nat.add_sub_cancel_left])
    rw [one_pow, pow_add]
    linear_combination x^h * x^j * hc
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hn), Nat.cast_zero, zero_mul, zero_mul]
    exact sum_eq_zero fun k hk => by
      have hk' : k < h := by have := mem_range.mp hk; omega
      simp [Nat.choose_eq_zero_of_lt hk']

theorem kernel_transform (n h : ℕ) (t : ℝ) :
    (∑ k ∈ range (n+1), (n.choose k : ℝ) * (-Real.exp (-t))^k * (k.choose h : ℝ)) =
      (-1:ℝ)^h * kernel n h t := by
  rw [choose_transform, kernel, ← sub_eq_add_neg,
    show (-Real.exp (-t))^h = (-1:ℝ)^h * Real.exp (-t)^h by rw [← mul_pow, neg_one_mul]]
  ring

theorem kernel_binEval (n d : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    (∑ k ∈ range (n+1), (n.choose k : ℝ) * (-Real.exp (-t))^k * binEval d c k) =
      ∑ h ∈ range (d+1), c h * (-1:ℝ)^h * kernel n h t := by
  simp only [binEval, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_assoc (c h), ← kernel_transform, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem kernel_bounds (n h : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ kernel n h t ∧ kernel n h t ≤ 1 := by
  have hx := Real.exp_pos (-t)
  have hy : 0 ≤ 1 - Real.exp (-t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  unfold kernel
  refine ⟨by positivity, ?_⟩
  by_cases hn : h ≤ n
  · have hs := add_pow (Real.exp (-t)) (1-Real.exp (-t)) n
    rw [add_sub_cancel, one_pow] at hs
    conv_rhs => rw [hs]
    have hle := single_le_sum
      (f := fun j => Real.exp (-t)^j * (1-Real.exp (-t))^(n-j) * (n.choose j : ℝ))
      (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hn))
    exact le_trans (le_of_eq (by ring)) hle
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hn)]

theorem kernel_suppression (n h : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    kernel n h t ≤ ((n:ℝ)*Real.exp (-t))^h *
      Real.exp (-((n:ℝ)*Real.exp (-t)) + h * Real.exp (-t)) := by
  let x := Real.exp (-t)
  have hx : 0 < x := Real.exp_pos _
  have hy : 0 ≤ 1-x := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  have hb : (n.choose h : ℝ) * x^h ≤ ((n:ℝ)*x)^h := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n h) (by positivity)
  have hpow : (1-x)^(n-h) ≤ Real.exp (-((n:ℝ)*x) + h*x) := by
    have hbase : 1-x ≤ Real.exp (-x) := by linarith only [Real.add_one_le_exp (-x)]
    refine (pow_le_pow_left₀ hy hbase (n-h)).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp_of_le
    have hc : (n:ℝ) ≤ ((n-h : ℕ) : ℝ) + h := by
      exact_mod_cast (show n ≤ n-h+h by omega)
    linarith only [mul_le_mul_of_nonneg_right hc hx.le]
  exact mul_le_mul hb hpow (by positivity) (by positivity)

end SteinerTime

#print axioms SteinerTime.choose_transform
#print axioms SteinerTime.kernel_transform
#print axioms SteinerTime.kernel_binEval
#print axioms SteinerTime.kernel_bounds
#print axioms SteinerTime.kernel_suppression
