import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace PositiveGap

def low (d p : ℝ) : ℝ := if p < 1 - d then d * p / (1 - p) else p

def high (d p : ℝ) : ℝ := max p (1 - d)

variable {d p q : ℝ}

private theorem denom_pos (hd : 0 ≤ d) (h : p < 1 - d) : 0 < 1 - p := by
  linarith

private theorem low_le_self (hd : 0 ≤ d) (hp : 0 ≤ p) : low d p ≤ p := by
  unfold low
  split
  · rename_i h
    apply (div_le_iff₀ (denom_pos hd h)).2
    rw [mul_comm d p]
    exact mul_le_mul_of_nonneg_left (by linarith) hp
  · exact le_rfl

private theorem low_weight (hd : 0 ≤ d) (h : p < 1 - d) :
    (1 - p) * low d p = d * p := by
  rw [low, ite_eq_left h, mul_comm (1 - p), div_mul_cancel₀ _ (denom_pos hd h).ne']

theorem low_bounds (hd : 0 ≤ d) (_hd1 : d ≤ 1/4) (hp : 0 ≤ p ∧ p ≤ 1) :
    0 ≤ low d p ∧ low d p ≤ high d p ∧ high d p ≤ 1 ∧ 1 - d ≤ high d p := by
  unfold high
  refine ⟨?_, (low_le_self hd hp.1).trans (le_max_left _ _),
    max_le hp.2 (sub_le_self _ hd), le_max_right _ _⟩
  unfold low
  split
  · rename_i h
    exact div_nonneg (mul_nonneg hd hp.1) (denom_pos hd h).le
  · exact hp.1

theorem low_mono (hd : 0 ≤ d) (_hd1 : d ≤ 1/4) (hp : 0 ≤ p ∧ p ≤ 1)
    (_hq : 0 ≤ q ∧ q ≤ 1) (hpq : p ≤ q) : low d p ≤ low d q := by
  by_cases h : q < 1 - d
  · have h' := lt_of_le_of_lt hpq h
    unfold low
    rw [ite_eq_left h', ite_eq_left h]
    apply (div_le_div_iff₀ (denom_pos hd h') (denom_pos hd h)).2
    nlinarith only [mul_le_mul_of_nonneg_left hpq hd]
  · exact (low_le_self hd hp.1).trans (by rw [low, ite_eq_right h]; exact hpq)

theorem balance (hd : 0 ≤ d) (_hd1 : d ≤ 1/4) (_hp : 0 ≤ p ∧ p ≤ 1) :
    p * high d p + (1 - p) * low d p = p := by
  by_cases h : p < 1 - d
  · rw [high, max_eq_right h.le, low_weight hd h]
    ring
  · rw [high, max_eq_left (le_of_not_gt h), low, ite_eq_right h]
    ring

theorem pair_floor (hd : 0 ≤ d) (hd1 : d ≤ 1/4) (hp : 0 ≤ p ∧ p ≤ 1)
    (hq : 0 ≤ q ∧ q ≤ 1) (hpq : p ≤ q) (hqv : q * (1 - q) ≤ d) :
    p * q ≤ p * min (high d p) (low d q) + (1 - p) * low d p := by
  by_cases h : q < 1 - d
  · have hlow : q - d ≤ low d q := by
      rw [low, ite_eq_left h]
      apply (le_div_iff₀ (denom_pos hd h)).2
      nlinarith only [hqv]
    have hmin : low d q ≤ high d p :=
      (low_le_self hd hq.1).trans (h.le.trans (le_max_right p (1 - d)))
    rw [min_eq_right hmin, low_weight hd (lt_of_le_of_lt hpq h)]
    calc
      p * q = p * (q - d) + d * p := by ring
      _ ≤ p * low d q + d * p := add_le_add (mul_le_mul_of_nonneg_left hlow hp.1) le_rfl
  · have hmin : high d p ≤ low d q := by
      rw [low, ite_eq_right h]
      exact max_le hpq (le_of_not_gt h)
    rw [min_eq_left hmin, balance hd hd1 hp]
    exact mul_le_of_le_one_right hp.1 hq.2

#print axioms low_bounds
#print axioms low_mono
#print axioms balance
#print axioms pair_floor

end PositiveGap

end
