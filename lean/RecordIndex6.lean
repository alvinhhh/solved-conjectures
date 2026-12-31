import RecordGeo
import RecordDiagonal

/-! Exact reduced coefficients through index 6. -/
noncomputable section
open Finset
namespace ForestPeak

theorem state_5_1 (p : ℝ) : coeff p (1-6*p) 1 =
    (1 + 6*p) / 2 := by
  rw [coeff_succ p (1-6*p) 0]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0]
  ring

theorem state_5_2 (p : ℝ) : coeff p (1-6*p) 2 =
    (7 + 81*p + 126*p^2) / 24 := by
  rw [coeff_succ p (1-6*p) 1]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0, geo_1, state_5_1]
  ring

theorem state_5_3 (p : ℝ) : coeff p (1-6*p) 3 =
    (9 + 151*p + 442*p^2 + 336*p^3) / 48 := by
  rw [coeff_succ p (1-6*p) 2]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0, geo_1, geo_2, state_5_1, state_5_2]
  ring

theorem state_5_4 (p : ℝ) : coeff p (1-6*p) 4 =
    (743 + 16102*p + 66705*p^2 + 96210*p^3 + 45360*p^4) / 5760 := by
  rw [coeff_succ p (1-6*p) 3]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0, geo_1, geo_2, geo_3, state_5_1, state_5_2, state_5_3]
  ring

theorem normal_5 (p : ℝ) : normal p 5 =
    (48263 + 310730*p + 698205*p^2 + 662490*p^3 + 226800*p^4) / 5760 := by
  norm_num [conv, sum_range_succ, d, normal, midVal, v, accum, coeff_head, state_5_1, state_5_2, state_5_3, state_5_4]
  ring

theorem state_6_1 (p : ℝ) : coeff p (1-7*p) 1 =
    (1 + 7*p) / 2 := by
  rw [coeff_succ p (1-7*p) 0]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0]
  ring

theorem state_6_2 (p : ℝ) : coeff p (1-7*p) 2 =
    (7 + 95*p + 168*p^2) / 24 := by
  rw [coeff_succ p (1-7*p) 1]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0, geo_1, state_6_1]
  ring

theorem state_6_3 (p : ℝ) : coeff p (1-7*p) 3 =
    (9 + 178*p + 593*p^2 + 504*p^3) / 48 := by
  rw [coeff_succ p (1-7*p) 2]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0, geo_1, geo_2, state_6_1, state_6_2]
  ring

theorem state_6_4 (p : ℝ) : coeff p (1-7*p) 4 =
    (743 + 19074*p + 90025*p^2 + 145230*p^3 + 75600*p^4) / 5760 := by
  rw [coeff_succ p (1-7*p) 3]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0, geo_1, geo_2, geo_3, state_6_1, state_6_2, state_6_3]
  ring

theorem state_6_5 (p : ℝ) : coeff p (1-7*p) 5 =
    (1075 + 33643*p + 200507*p^2 + 461525*p^3 + 459618*p^4 + 166320*p^5) / 11520 := by
  rw [coeff_succ p (1-7*p) 4]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0, geo_1, geo_2, geo_3, geo_4, state_6_1, state_6_2, state_6_3, state_6_4]
  ring

theorem normal_6 (p : ℝ) : normal p 6 =
    (121887 + 1046768*p + 3325117*p^2 + 4991640*p^3 + 3589308*p^4 + 997920*p^5) / 11520 := by
  norm_num [conv, sum_range_succ, d, normal, midVal, v, accum, coeff_head, state_6_1, state_6_2, state_6_3, state_6_4, state_6_5]
  ring

end ForestPeak
