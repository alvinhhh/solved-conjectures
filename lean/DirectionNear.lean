import DirectionScaled
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CriticalDirection

private theorem fp_ratio {t : ℝ} (ht : 0 < t) :
    0 ≤ Fp t / F t ∧ Fp t / F t ≤ 1 := by
  constructor
  · apply div_nonneg _ (F_pos ht).le
    apply div_nonneg _ (sq_nonneg _)
    have h := Real.one_sub_le_exp_neg t
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos t)] at h
    linarith
  · rw [div_le_iff₀ (F_pos ht), one_mul]
    unfold Fp F
    field_simp
    linarith [Real.add_one_le_exp t]

-- Squaring the tangent bound at 2 for exp (y / 2) gives a quadratic
-- lower bound on exp y, hence a linear bound on F y.
private theorem f_line {y : ℝ} (hy : 0 < y) : 54 / 5 * y - 32 ≤ F y := by
  by_cases h : y ≤ 2
  · linarith [F_pos hy]
  have h4 : 54 ≤ Real.exp 4 := by
    have hh := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4
    rw [← Real.exp_nat_mul] at hh
    norm_num at hh
    linarith
  have he : 54 * (y / 2 - 1)^2 ≤ Real.exp y := by
    calc
      _ ≤ Real.exp 4 * Real.exp (y / 2 - 2)^2 := by
        refine mul_le_mul h4 (pow_le_pow_left₀ (by linarith) ?_ 2)
          (sq_nonneg _) (Real.exp_pos _).le
        linarith [Real.add_one_le_exp (y / 2 - 2)]
      _ = Real.exp y := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
  apply (le_div_iff₀ hy).mpr
  linarith only [he, sq_nonneg (27*y - 110)]

private theorem fx_bound {x : ℝ} (hx : 0 < x) (hu : x ≤ 1/100) :
    99 / 100 * F x ≤ 1 := by
  have h := Real.one_sub_le_exp_neg x
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos x)] at h
  unfold F
  rw [← mul_div_assoc, div_le_iff₀ hx]
  linarith only [h, mul_le_mul_of_nonneg_left hu
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hx.le))]

theorem near_pos {x y : ℝ} (hx : 0 < x) (hu : x ≤ 1/100)
    (hxy : x < y) (hg : y - x ≤ 16) : 0 < scaled (107/10) x y := by
  have hy := hx.trans hxy
  have fx := F_pos hx
  have fy := F_pos hy
  have q := div_pos fx fy
  have a := mul_nonneg (fp_ratio hx).1
    (add_nonneg (sub_nonneg.mpr hxy.le) (div_pos zero_lt_two fy).le)
  unfold scaled
  rcases le_total (y - x) (2 / F x) with h | h
  · have b := mul_nonpos_of_nonneg_of_nonpos (fp_ratio hy).1 (sub_nonpos.mpr h)
    linarith only [q, a, b, div_pos fy fx]
  · have b := mul_le_mul_of_nonneg_right (fp_ratio hy).2 (sub_nonneg.mpr h)
    have d := fx_bound hx hu
    have e : 198 / 100 ≤ 2 / F x := (le_div_iff₀ fx).mpr (by linarith only [d])
    have r : 99 / 100 * F y ≤ F y / F x := by
      rw [le_div_iff₀ fx]
      linarith only [mul_le_mul_of_nonneg_left d fy.le]
    linarith only [hx, hg, q, a, b, e, r, f_line hy]

#print axioms near_pos
end CriticalDirection
