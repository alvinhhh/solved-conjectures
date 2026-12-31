import RecordGeo
import RecordDiagonal

/-! Exact reduced coefficients through index 7. -/
noncomputable section
open Finset
namespace ForestPeak

theorem state_7_1 (p : ℝ) : coeff p (1-8*p) 1 =
    (1 + 8*p) / 2 := by
  rw [coeff_succ p (1-8*p) 0]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0]
  ring

theorem state_7_2 (p : ℝ) : coeff p (1-8*p) 2 =
    (7 + 109*p + 216*p^2) / 24 := by
  rw [coeff_succ p (1-8*p) 1]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0, geo_1, state_7_1]
  ring

theorem state_7_3 (p : ℝ) : coeff p (1-8*p) 3 =
    (9 + 205*p + 766*p^2 + 720*p^3) / 48 := by
  rw [coeff_succ p (1-8*p) 2]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0, geo_1, geo_2, state_7_1, state_7_2]
  ring

theorem state_7_4 (p : ℝ) : coeff p (1-8*p) 4 =
    (743 + 22046*p + 116805*p^2 + 208470*p^3 + 118800*p^4) / 5760 := by
  rw [coeff_succ p (1-8*p) 3]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0, geo_1, geo_2, geo_3, state_7_1, state_7_2, state_7_3]
  ring

theorem state_7_5 (p : ℝ) : coeff p (1-8*p) 5 =
    (1075 + 39018*p + 261249*p^2 + 665530*p^3 + 725688*p^4 + 285120*p^5) / 11520 := by
  rw [coeff_succ p (1-8*p) 4]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0, geo_1, geo_2, geo_3, geo_4, state_7_1, state_7_2, state_7_3, state_7_4]
  ring

theorem state_7_6 (p : ℝ) : coeff p (1-8*p) 6 =
    (203723 + 8696007*p + 69159223*p^2 + 224031465*p^3 + 351183798*p^4 + 265638744*p^5 + 77837760*p^6) / 2903040 := by
  rw [coeff_succ p (1-8*p) 5]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0, geo_1, geo_2, geo_3, geo_4, geo_5, state_7_1, state_7_2, state_7_3, state_7_4, state_7_5]
  ring

theorem normal_7 (p : ℝ) : normal p 7 =
    (37310219 + 406479381*p + 1698537211*p^2 + 3563927955*p^3 + 4016193930*p^4 + 2326497768*p^5 + 544864320*p^6) / 2903040 := by
  norm_num [conv, sum_range_succ, d, normal, midVal, v, accum, coeff_head, state_7_1, state_7_2, state_7_3, state_7_4, state_7_5, state_7_6]
  ring

end ForestPeak
