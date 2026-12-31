import RecordGeo
import RecordDiagonal

/-! Exact reduced coefficients through index 9. -/
noncomputable section
open Finset
namespace ForestPeak

theorem state_9_1 (p : ℝ) : coeff p (1-10*p) 1 =
    (1 + 10*p) / 2 := by
  rw [coeff_succ p (1-10*p) 0]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0]
  ring

theorem state_9_2 (p : ℝ) : coeff p (1-10*p) 2 =
    (7 + 137*p + 330*p^2) / 24 := by
  rw [coeff_succ p (1-10*p) 1]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0, geo_1, state_9_1]
  ring

theorem state_9_3 (p : ℝ) : coeff p (1-10*p) 3 =
    (9 + 259*p + 1178*p^2 + 1320*p^3) / 48 := by
  rw [coeff_succ p (1-10*p) 2]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0, geo_1, geo_2, state_9_1, state_9_2]
  ring

theorem state_9_4 (p : ℝ) : coeff p (1-10*p) 4 =
    (743 + 27990*p + 180745*p^2 + 384810*p^3 + 257400*p^4) / 5760 := by
  rw [coeff_succ p (1-10*p) 3]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0, geo_1, geo_2, geo_3, state_9_1, state_9_2, state_9_3]
  ring

theorem state_9_5 (p : ℝ) : coeff p (1-10*p) 5 =
    (1075 + 49768*p + 406625*p^2 + 1236440*p^3 + 1583028*p^4 + 720720*p^5) / 11520 := by
  rw [coeff_succ p (1-10*p) 4]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0, geo_1, geo_2, geo_3, geo_4, state_9_1, state_9_2, state_9_3, state_9_4]
  ring

theorem state_9_6 (p : ℝ) : coeff p (1-10*p) 6 =
    (203723 + 11140683*p + 108239173*p^2 + 418766145*p^3 + 771042888*p^4 + 675950940*p^5 + 227026800*p^6) / 2903040 := by
  rw [coeff_succ p (1-10*p) 5]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0, geo_1, geo_2, geo_3, geo_4, geo_5, state_9_1, state_9_2, state_9_3, state_9_4, state_9_5]
  ring

theorem state_9_7 (p : ℝ) : coeff p (1-10*p) 7 =
    (316001 + 19866737*p + 220860511*p^2 + 1021409683*p^3 + 2408222376*p^4 + 3053242836*p^5 + 1983949200*p^6 + 518918400*p^7) / 5806080 := by
  rw [coeff_succ p (1-10*p) 6]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0, geo_1, geo_2, geo_3, geo_4, geo_5, geo_6, state_9_1, state_9_2, state_9_3, state_9_4, state_9_5, state_9_6]
  ring

theorem state_9_8 (p : ℝ) : coeff p (1-10*p) 8 =
    (60312439 + 4274394236*p + 52979081990*p^2 + 281717073760*p^3 + 798702346575*p^4 + 1303502960340*p^5 + 1230362841780*p^6 + 624933954000*p^7 + 132324192000*p^8) / 1393459200 := by
  rw [coeff_succ p (1-10*p) 7]
  norm_num [conv, sum_range_succ, d, q, coeff_head, geo_0, geo_1, geo_2, geo_3, geo_4, geo_5, geo_6, geo_7, state_9_1, state_9_2, state_9_3, state_9_4, state_9_5, state_9_6, state_9_7]
  ring

theorem normal_9 (p : ℝ) : normal p 9 =
    (24451805239 + 389002381764*p + 2478581302190*p^2 + 8452394080920*p^3 + 17120008938375*p^4 + 21300031185300*p^5 + 16010467000020*p^6 + 6682999122000*p^7 + 1190917728000*p^8) / 1393459200 := by
  norm_num [conv, sum_range_succ, d, normal, midVal, v, accum, coeff_head, state_9_1, state_9_2, state_9_3, state_9_4, state_9_5, state_9_6, state_9_7, state_9_8]
  ring

end ForestPeak
