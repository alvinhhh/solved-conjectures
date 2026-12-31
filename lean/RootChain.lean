import RootLower
import RootUpper
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace RootChain

theorem cubic {t : ℝ} (ht : 0 ≤ t) : t ^ (3 / 2 : ℝ) = Real.sqrt t ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht]
  norm_num

/-- The strict version of Chesneau's equation (5), including x = 1. -/
theorem chain (x : ℝ) (hx : 1 ≤ x) :
    2 / 3 * ((x+2) ^ (3/2 : ℝ) - x ^ (3/2 : ℝ) -
      (x+1) ^ (3/2 : ℝ) + (x-1) ^ (3/2 : ℝ)) < 1 / Real.sqrt x ∧
    1 / Real.sqrt x < 4 / 3 * ((x+1) ^ (3/2 : ℝ) - 2*x ^ (3/2 : ℝ) +
      (x-1) ^ (3/2 : ℝ)) ∧
    4 / 3 * ((x+1) ^ (3/2 : ℝ) - 2*x ^ (3/2 : ℝ) +
      (x-1) ^ (3/2 : ℝ)) < Real.sqrt (x+1) - Real.sqrt (x-1) := by
  have h : 0 < x := zero_lt_one.trans_le hx
  have hm := sub_nonneg.mpr hx
  have hp : 0 < x+1 := by positivity
  have hq : 0 < x+2 := by positivity
  rw [cubic hq.le, cubic h.le, cubic hp.le, cubic hm]
  have he : Real.sqrt (x-1) ^ 2 = Real.sqrt x ^ 2 - 1 := by
    rw [Real.sq_sqrt hm, Real.sq_sqrt h.le]
  have hf : Real.sqrt (x+1) ^ 2 = Real.sqrt x ^ 2 + 1 := by
    rw [Real.sq_sqrt hp.le, Real.sq_sqrt h.le]
  have hg : Real.sqrt (x+2) ^ 2 = Real.sqrt x ^ 2 + 2 := by
    rw [Real.sq_sqrt hq.le, Real.sq_sqrt h.le]
  have hb := Real.sqrt_pos.2 h
  have hc := Real.sqrt_pos.2 hp
  have hu := Real.one_le_sqrt.mpr hx
  exact ⟨RootLower.lower _ _ _ _ (Real.sqrt_nonneg _) hb hc (Real.sqrt_pos.2 hq)
    hu he hf hg, RootUpper.upper _ _ _ (Real.sqrt_nonneg _) hb hc hu he hf⟩

end RootChain
