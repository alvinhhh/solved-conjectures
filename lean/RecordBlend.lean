import RecordReduced
import RecordExtraction
import RecordError

/-! Exponential mixing in the excess index recovers ordinary powers of
1 - D/n. All coefficient sums are finite. -/
noncomputable section
open Finset
namespace ForestPeak

theorem blend_prev (a : ℝ) (m : ℕ) : blend a (m+1) columnPrev = blend a m column := by
  funext k
  rw [blend, sum_range_succ', blend]
  simp only [columnPrev, Nat.add_sub_add_right, zero_mul, add_zero]

theorem blend_et (a : ℝ) (m k : ℕ) :
    (∑ i ∈ range (m+1+1), (((m+1 : ℕ) : ℝ) - i) * column i k * et a (m+1-i)) =
      a * blend a m column k := by
  rw [sum_range_succ, sub_self, zero_mul, zero_mul, add_zero, blend, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have e := et_transfer a (Nat.le_of_lt_succ (mem_range.mp hi))
  linarith only [congrArg (fun c : ℝ => c*column i k) e]

theorem blend_step (a : ℝ) (m k : ℕ) :
    ((m : ℝ)+1)*blend a (m+1) column k =
      a * blend a m column k - conv d (blend a m column) k := by
  rw [← blend_et, ← blend_prev a m, ← blend_conv, blend, blend, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_succ]
  linarith only [congrArg (fun r : ℝ => r*et a (m+1-i)) (column_mul i k)]

theorem blend_power {a : ℝ} (ha : 0 < a) (m : ℕ) :
    blend a m column = fun k => et a m * power a⁻¹ m k := by
  induction m with
  | zero =>
    funext k
    simp [blend, column, power, et_zero]
  | succ m ih =>
    funext k
    apply mul_left_cancel₀ (show (m : ℝ)+1 ≠ 0 by positivity)
    rw [blend_step, ih, conv_rscale, ← mul_assoc ((m : ℝ)+1) (et a (m+1)),
      et_next, show power a⁻¹ (m+1) = step a⁻¹ (power a⁻¹ m) by rfl, step]
    field_simp

theorem sum_one (b : Seq) (k : ℕ) : conv (fun _ => 1) b (k+1) = accum b k := by
  rw [conv_swap, conv, accum]
  simp only [mul_one]

theorem blend_diag (a : ℝ) (k : ℕ) :
    conv (fun _ => 1) (blend a 0 column) (k+1) -
    conv (fun _ => 1) (blend a 0 columnPrev) (k+1) = (k : ℝ)+1 := by
  simp [blend, column, columnPrev, et_zero, conv]

theorem blend_interior {a : ℝ} (ha : 0 < a) (m k : ℕ)
    (e : a = (k : ℝ)+1+((m : ℝ)+1)) :
    conv (fun _ => 1) (blend a (m+1) column) (k+1) -
      conv (fun _ => 1) (blend a (m+1) columnPrev) (k+1) =
      et a (m+1) * midVal (k+1) (power a⁻¹ m) / a := by
  have hc : ∀ j, conv (fun _ => 1) (blend a j column) (k+1) =
      et a j * accum (power a⁻¹ j) k := by
    intro j
    rw [blend_power ha, conv_rscale, sum_one]
  rw [blend_prev, hc, hc, show power a⁻¹ (m+1) = step a⁻¹ (power a⁻¹ m) by rfl,
    accum_step_eq, midVal,
    Nat.add_sub_cancel, Nat.cast_succ, eq_div_iff ha.ne']
  have he := et_next a m
  let b := power a⁻¹ m
  have ht : a * et a m * accum b k =
      ((m : ℝ)+1)*et a (m+1)*accum b k := by rw [he]
  have h₁ := congrArg (fun r : ℝ => r * et a (m+1) * accum b k) e
  have h₂ := congrArg (fun r : ℝ => r * et a (m+1) * v b k) (mul_inv_cancel₀ ha.ne')
  dsimp only [b] at ht h₁ h₂
  linarith only [ht, h₁, h₂]

end ForestPeak
