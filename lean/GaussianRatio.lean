import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Filter MeasureTheory
open scoped Topology

namespace GaussianRatio

noncomputable def boundaryNumerator (t : ℝ) : ℝ := Real.exp t + 1 + 1

noncomputable def boundaryDenominator (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..t, Real.exp x + Real.exp (t - x) + 1

noncomputable def R (t : ℝ) : ℝ := (Real.exp t + 2) / (2 * (Real.exp t - 1) + t)

theorem boundaryNumerator_eq (t : ℝ) : boundaryNumerator t = Real.exp t + 2 := by
  unfold boundaryNumerator
  ring

theorem boundaryDenominator_eq (t : ℝ) :
    boundaryDenominator t = 2 * (Real.exp t - 1) + t := by
  have hx : IntervalIntegrable Real.exp volume 0 t :=
    Real.continuous_exp.intervalIntegrable 0 t
  have hy : Continuous (fun x : ℝ => Real.exp (t - x)) :=
    Real.continuous_exp.comp (continuous_const.sub continuous_id)
  have hz : IntervalIntegrable (fun x : ℝ => Real.exp (t - x)) volume 0 t :=
    hy.intervalIntegrable 0 t
  unfold boundaryDenominator
  rw [intervalIntegral.integral_add (hx.add hz) (intervalIntegrable_const (c := (1 : ℝ))),
    intervalIntegral.integral_add hx hz, intervalIntegral.integral_comp_sub_left Real.exp t,
    sub_self, sub_zero, integral_exp, intervalIntegral.integral_const, smul_eq_mul,
    Real.exp_zero]
  ring

theorem boundaryNumerator_pos (t : ℝ) : 0 < boundaryNumerator t := by
  rw [boundaryNumerator_eq]
  linarith [Real.exp_pos t]

theorem boundaryDenominator_pos {t : ℝ} (ht : 0 < t) : 0 < boundaryDenominator t := by
  rw [boundaryDenominator_eq]
  linarith [Real.add_one_le_exp t]

theorem boundaryRatio_eq_R (t : ℝ) :
    boundaryNumerator t / boundaryDenominator t = R t := by
  rw [boundaryNumerator_eq, boundaryDenominator_eq, R]

theorem R_eight_lt_nine : R 8 < R 9 := by
  have h8 : 8 + (1 : ℝ) ≤ Real.exp 8 := Real.add_one_le_exp 8
  have h9 : 2 * Real.exp 8 ≤ Real.exp 9 := by
    rw [show (9 : ℝ) = 1 + 8 by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos 8).le
  unfold R
  have hd8 : 0 < 2 * (Real.exp 8 - 1) + 8 := by linarith
  have hd9 : 0 < 2 * (Real.exp 9 - 1) + 9 := by linarith
  rw [div_lt_div_iff₀ hd8 hd9]
  linarith only [h8, h9]

theorem boundaryRatio_eight_lt_nine :
    boundaryNumerator 8 / boundaryDenominator 8 <
      boundaryNumerator 9 / boundaryDenominator 9 := by
  rw [boundaryRatio_eq_R, boundaryRatio_eq_R]
  exact R_eight_lt_nine

theorem eventually_boundaryRatio_lt {ι : Type*} {l : Filter ι} {n8 d8 n9 d9 : ι → ℝ}
    (hn8 : Tendsto n8 l (𝓝 (boundaryNumerator 8)))
    (hd8 : Tendsto d8 l (𝓝 (boundaryDenominator 8)))
    (hn9 : Tendsto n9 l (𝓝 (boundaryNumerator 9)))
    (hd9 : Tendsto d9 l (𝓝 (boundaryDenominator 9))) :
    ∀ᶠ i in l, n8 i / d8 i < n9 i / d9 i := by
  have h8 := hn8.div hd8 (boundaryDenominator_pos (t := 8) (by norm_num)).ne'
  have h9 := hn9.div hd9 (boundaryDenominator_pos (t := 9) (by norm_num)).ne'
  exact h8.eventually_lt h9 boundaryRatio_eight_lt_nine

end GaussianRatio
