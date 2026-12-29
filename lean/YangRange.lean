import YangBase
import Mathlib.Analysis.Complex.ExponentialBounds

open Set Filter Topology
noncomputable section
namespace YangSharp

private theorem log_bounds :
    (3:ℝ)/2 < Real.log (3 + 2 * Real.sqrt 2) ∧ Real.log (3 + 2 * Real.sqrt 2) < 2 := by
  have hlo : (5:ℝ)/4 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hhi : Real.sqrt 2 < (3:ℝ)/2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have h2 : (5:ℝ)/2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  constructor
  · rw [Real.lt_log_iff_exp_lt (by positivity)]
    have h3 : Real.exp (3 / 2) ^ 2 < (3:ℝ)^3 := by
      rw [← Real.exp_nat_mul, show (↑(2:ℕ) : ℝ) * (3 / 2) = ↑(3:ℕ) * (1:ℝ) by norm_num,
        Real.exp_nat_mul]
      exact pow_lt_pow_left₀ h1 (Real.exp_pos _).le (by decide)
    nlinarith [Real.exp_pos (3/2)]
  · rw [Real.log_lt_iff_lt_exp (by positivity), show Real.exp 2 = Real.exp 1 * Real.exp 1 by
      rw [← Real.exp_add]; norm_num]
    nlinarith

theorem endpoint_bounds : 1 < endpoint ∧ endpoint < 2 := by
  obtain ⟨hl, hu⟩ := log_bounds
  have h := Real.log_pos (show 1 < Real.log (3 + 2 * Real.sqrt 2) by linarith)
  have hpos : 0 < Real.log (3 + 2 * Real.sqrt 2) := by linarith
  unfold endpoint
  constructor
  · rw [lt_div_iff₀ h, one_mul]
    exact Real.log_lt_log hpos hu
  · rw [div_lt_iff₀ h, two_mul, ← Real.log_mul hpos.ne' hpos.ne']
    apply Real.log_lt_log (by norm_num)
    nlinarith

theorem log_constant : Real.log (3 + 2 * Real.sqrt 2) = 2 * Real.arsinh 1 := by
  have ha : 0 < 1 + Real.sqrt 2 := by positivity
  have heq : 3 + 2 * Real.sqrt 2 = (1 + Real.sqrt 2) * (1 + Real.sqrt 2) := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  rw [heq, Real.log_mul ha.ne' ha.ne', two_mul]
  norm_num [Real.arsinh]

/-- At the left endpoint of the argument interval the quotient is at least one
precisely up to the order used in the conjecture. -/
theorem ratio_zero_iff {p : ℝ} (hp : 0 < p) :
    1 ≤ ns 0 / power p 0 ↔ p ≤ endpoint := by
  have hc : 1 < Real.log (3 + 2 * Real.sqrt 2) := by linarith [log_bounds.1]
  have ha := Real.log_pos hc
  have hn : 0 < Real.log (3 + 2 * Real.sqrt 2) := by linarith
  have half : 0 < (1:ℝ) / 2 := by norm_num
  have hr := Real.rpow_pos_of_pos half (1/p)
  rw [ns, sub_zero, add_zero, div_one, ← log_constant, power, Real.zero_rpow hp.ne',
    add_zero, le_div_iff₀ hr, one_mul, ← Real.log_le_log_iff hr (one_div_pos.mpr hn),
    Real.log_rpow half, Real.log_div one_ne_zero (by norm_num), Real.log_one,
    Real.log_div one_ne_zero hn.ne', Real.log_one, endpoint, le_div_iff₀ ha]
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hp]
  constructor <;> intro h <;> nlinarith

end YangSharp
