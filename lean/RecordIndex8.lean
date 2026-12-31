import RecordGeo
import RecordDiagonal

/-! Exact reduced coefficients through index 8. -/
noncomputable section
open Finset
namespace ForestPeak

theorem state_8_1 (p : ℝ) : coeff p (1-9*p) 1 =
    (1 + 9*p) / 2 := by
  rw [coeff_succ p (1-9*p) 0]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0]
  ring

theorem state_8_2 (p : ℝ) : coeff p (1-9*p) 2 =
    (7 + 123*p + 270*p^2) / 24 := by
  rw [coeff_succ p (1-9*p) 1]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0, geo_1, state_8_1]
  ring

theorem state_8_3 (p : ℝ) : coeff p (1-9*p) 3 =
    (9 + 232*p + 961*p^2 + 990*p^3) / 48 := by
  rw [coeff_succ p (1-9*p) 2]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0, geo_1, geo_2, state_8_1, state_8_2]
  ring

theorem state_8_4 (p : ℝ) : coeff p (1-9*p) 4 =
    (743 + 25018*p + 147045*p^2 + 287730*p^3 + 178200*p^4) / 5760 := by
  rw [coeff_succ p (1-9*p) 3]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0, geo_1, geo_2, geo_3, state_8_1, state_8_2, state_8_3]
  ring

theorem state_8_5 (p : ℝ) : coeff p (1-9*p) 5 =
    (1075 + 44393*p + 329955*p^2 + 921855*p^3 + 1092618*p^4 + 463320*p^5) / 11520 := by
  rw [coeff_succ p (1-9*p) 4]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0, geo_1, geo_2, geo_3, geo_4, state_8_1, state_8_2, state_8_3, state_8_4]
  ring

theorem state_8_6 (p : ℝ) : coeff p (1-9*p) 6 =
    (203723 + 9918345*p + 87616501*p^2 + 311371515*p^3 + 530644968*p^4 + 433246212*p^5 + 136216080*p^6) / 2903040 := by
  rw [coeff_succ p (1-9*p) 5]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0, geo_1, geo_2, geo_3, geo_4, geo_5, state_8_1, state_8_2, state_8_3, state_8_4, state_8_5]
  ring

theorem state_8_7 (p : ℝ) : coeff p (1-9*p) 7 =
    (316001 + 17654730*p + 178368556*p^2 + 757505994*p^3 + 1652828751*p^4 + 1951386444*p^5 + 1186917300*p^6 + 291891600*p^7) / 5806080 := by
  rw [coeff_succ p (1-9*p) 6]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0, geo_1, geo_2, geo_3, geo_4, geo_5, geo_6, state_8_1, state_8_2, state_8_3, state_8_4, state_8_5, state_8_6]
  ring

theorem normal_8 (p : ℝ) : normal p 8 =
    (88125829 + 1175578539*p + 6166789211*p^2 + 16870738017*p^3 + 26371251144*p^4 + 23783296572*p^5 + 11538579600*p^6 + 2335132800*p^7) / 5806080 := by
  norm_num [conv, sum_range_succ, d, normal, midVal, v, accum, coeff_head, state_8_1, state_8_2, state_8_3, state_8_4, state_8_5, state_8_6, state_8_7]
  ring

end ForestPeak
