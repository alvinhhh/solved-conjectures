import RecordGeo
import RecordDiagonal

/-! Exact reduced coefficients through index 4. -/
noncomputable section
open Finset
namespace ForestPeak

theorem normal_1 (p : ℝ) : normal p 1 =
    1 := by
  norm_num [conv, sum_range_succ, d, normal, midVal, v, accum, coeff_head]

theorem state_2_1 (p : ℝ) : coeff p (1-3*p) 1 =
    (1 + 3*p) / 2 := by
  rw [coeff_succ p (1-3*p) 0]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0]
  ring

theorem normal_2 (p : ℝ) : normal p 2 =
    (5 + 6*p) / 2 := by
  norm_num [conv, sum_range_succ, d, normal, midVal, v, accum, coeff_head, state_2_1]
  ring

theorem state_3_1 (p : ℝ) : coeff p (1-4*p) 1 =
    (1 + 4*p) / 2 := by
  rw [coeff_succ p (1-4*p) 0]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0]
  ring

theorem state_3_2 (p : ℝ) : coeff p (1-4*p) 2 =
    (7 + 53*p + 60*p^2) / 24 := by
  rw [coeff_succ p (1-4*p) 1]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0, geo_1, state_3_1]
  ring

theorem normal_3 (p : ℝ) : normal p 3 =
    (103 + 279*p + 180*p^2) / 24 := by
  norm_num [conv, sum_range_succ, d, normal, midVal, v, accum, coeff_head, state_3_1, state_3_2]
  ring

theorem state_4_1 (p : ℝ) : coeff p (1-5*p) 1 =
    (1 + 5*p) / 2 := by
  rw [coeff_succ p (1-5*p) 0]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0]
  ring

theorem state_4_2 (p : ℝ) : coeff p (1-5*p) 2 =
    (7 + 67*p + 90*p^2) / 24 := by
  rw [coeff_succ p (1-5*p) 1]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0, geo_1, state_4_1]
  ring

theorem state_4_3 (p : ℝ) : coeff p (1-5*p) 3 =
    (9 + 124*p + 313*p^2 + 210*p^3) / 48 := by
  rw [coeff_succ p (1-5*p) 2]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0, geo_1, geo_2, state_4_1, state_4_2]
  ring

theorem normal_4 (p : ℝ) : normal p 4 =
    (301 + 1345*p + 1882*p^2 + 840*p^3) / 48 := by
  norm_num [conv, sum_range_succ, d, normal, midVal, v, accum, coeff_head, state_4_1, state_4_2, state_4_3]
  ring

end ForestPeak
