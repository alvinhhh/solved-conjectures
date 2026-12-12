import FosTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Fos
open MeasureTheory

private theorem affine_midpoint (x w a b : ℝ) :
    (∫ q in x..(x + w), a + b * (q - (x + w / 2))) = w * a := by
  have flip (q : ℝ) : x + (x + w) - q - (x + w / 2) = -(q - (x + w / 2)) := by
    ring
  have reflected := intervalIntegral.integral_comp_sub_left (a := x) (b := x + w)
    (fun q : ℝ => q - (x + w / 2)) (x + (x + w))
  simp only [flip, intervalIntegral.integral_neg, add_sub_cancel_right,
    add_sub_cancel_left] at reflected
  have centered : (∫ q in x..(x + w), q - (x + w / 2)) = 0 := by
    linarith only [reflected]
  have hlin : Continuous (fun q : ℝ => b * (q - (x + w / 2))) :=
    continuous_const.mul (continuous_id.sub continuous_const)
  rw [intervalIntegral.integral_add (intervalIntegrable_const (c := a))
    (hlin.intervalIntegrable x (x + w)), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, centered, mul_zero, add_zero,
    add_sub_cancel_left, smul_eq_mul]

private theorem midpoint_error (h d e : ℝ → ℝ) (C : ℝ) (htest : QuotaTest h d e C)
    (x w : ℝ) (hx : 0 ≤ x) (hw : 0 ≤ w) (hxw : x + w ≤ 1)
    (hm : x + w / 2 ∈ Set.Icc (0 : ℝ) 1) :
    |(∫ q in x..(x + w), h q) - w * h (x + w / 2)| ≤ C * w ^ 2 * w := by
  let m := x + w / 2
  let L := fun q : ℝ => h m + d m * (q - m)
  have hc : Continuous L :=
    continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  have hL : (∫ q in x..(x + w), L q) = w * h m := affine_midpoint x w (h m) (d m)
  have err : ‖∫ q in x..(x + w), h q - L q‖ ≤ C * w ^ 2 * |x + w - x| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro q hq
    rw [Set.uIoc_of_le (le_add_of_nonneg_right hw)] at hq
    have hunit : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.trans hq.1.le, hq.2.trans hxw⟩
    rw [Real.norm_eq_abs]
    refine (htest.first_order m hm q hunit).trans (mul_le_mul_of_nonneg_left ?_ htest.pos.le)
    dsimp only [m]
    exact sq_le_sq' (by linarith only [hw, hq.1]) (by linarith only [hw, hq.2])
  rw [Real.norm_eq_abs, intervalIntegral.integral_sub (htest.continuous.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), hL, add_sub_cancel_left, abs_of_nonneg hw] at err
  exact err

theorem midpoint_bound (h d e : ℝ → ℝ) (C : ℝ) (htest : QuotaTest h d e C)
    (x w t : ℝ) (hx : 0 ≤ x) (hw : 0 ≤ w) (hxw : x + w ≤ 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let z := x + w / 2 - t
    |(∫ q in x..(x + w), h q) - w * (h t + d t * z + e t / 2 * z ^ 2)| ≤
      C * w * (w ^ 2 + |z| ^ 3) := by
  let m := x + w / 2
  have hm : m ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [m]
    exact ⟨by linarith only [hx, hw], by linarith only [hxw, hw]⟩
  let P := h t + d t * (m - t) + e t / 2 * (m - t) ^ 2
  calc
    |(∫ q in x..(x + w), h q) - w * P| ≤
        |(∫ q in x..(x + w), h q) - w * h m| + |w * h m - w * P| :=
      abs_sub_le _ _ _
    _ ≤ C * w ^ 2 * w + w * (C * |m - t| ^ 3) := by
      refine add_le_add (midpoint_error h d e C htest x w hx hw hxw hm) ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left (htest.second_order t ht m hm) hw
    _ = C * w * (w ^ 2 + |m - t| ^ 3) := by ring

end Fos

#print axioms Fos.midpoint_bound
