import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
The three nonzero terms of the real interpolation for m = 64, k = 62.
The load is real. This file makes no fractional sampling assumption.
-/
noncomputable section
namespace CommitteeReal
open Set

def value (r : ℝ) : ℝ :=
  1 - 62 * (1 / 32 : ℝ) ^ r + 1891 * (1 / 2016 : ℝ) ^ r

theorem at_one : value 1 = 1 / 2016 := by
  norm_num [value, Real.rpow_one]

private theorem clear_power {a : ℝ} (ha : 0 ≤ a) :
    (a ^ ((65 : ℝ) / 64)) ^ (64 : ℕ) = a ^ (65 : ℕ) := by
  rw [← Real.rpow_mul_natCast ha, show (65 : ℝ) / 64 * (64 : ℕ) = ↑(65 : ℕ) by norm_num,
    Real.rpow_natCast]

theorem negative : value (65 / 64) < -629 / 336000 := by
  have h₁ : (947 : ℝ) / 32000 < (1 / 32 : ℝ) ^ ((65 : ℝ) / 64) := by
    apply lt_of_pow_lt_pow_left₀ 64 (Real.rpow_nonneg (by norm_num) _)
    rw [clear_power (by norm_num)]
    norm_num
  have h₂ : (1 / 2016 : ℝ) ^ ((65 : ℝ) / 64) < 888 / 2016000 := by
    apply lt_of_pow_lt_pow_left₀ 64 (by norm_num)
    rw [clear_power (by norm_num)]
    norm_num
  unfold value
  linarith only [h₁, h₂]

theorem continuous_value : Continuous value := by
  unfold value
  exact (continuous_const.sub (continuous_const.mul
    (Real.continuous_const_rpow (by norm_num)))).add
    (continuous_const.mul (Real.continuous_const_rpow (by norm_num)))

theorem small_values {z : ℝ} (hz : 0 < z) (h : z ≤ 1 / 2016) :
    ∃ r ∈ Icc (1 : ℝ) (65 / 64), value r = z := by
  exact intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 65 / 64)
    continuous_value.continuousOn (show z ∈ Icc (value (65 / 64)) (value 1) from
      ⟨by linarith only [negative, hz], at_one.symm ▸ h⟩)

theorem unbounded_efficiency (M : ℝ) :
    ∃ r ∈ Icc (1 : ℝ) (65 / 64), 0 < value r ∧ value r < 1 ∧
      M < -r * Real.log (value r) / 64 := by
  let u := 64 * |M| + 1
  have hu : 0 < u := by unfold u; positivity
  have he : Real.exp (-u) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact neg_neg_of_pos hu
  have hp : 0 < Real.exp (-u) / 2016 := by positivity
  obtain ⟨r, hr, hz⟩ := small_values hp (by linarith only [he])
  refine ⟨r, hr, hz.symm ▸ hp, ?_, ?_⟩
  · rw [hz]
    linarith only [he]
  · rw [hz, Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
    have hl : 0 < Real.log 2016 := Real.log_pos (by norm_num)
    have hr' := mul_le_mul_of_nonneg_right hr.1 (add_pos hu hl).le
    have hm : 64 * M < u := by unfold u; linarith only [le_abs_self M]
    linarith only [hr', hm, hl]

#print axioms value
#print axioms at_one
#print axioms negative
#print axioms continuous_value
#print axioms small_values
#print axioms unbounded_efficiency
end CommitteeReal
