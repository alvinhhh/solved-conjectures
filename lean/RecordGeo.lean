import RecordSystem

/-! First eight coefficients of the logarithmic derivative. -/
noncomputable section
open Finset
namespace ForestPeak

theorem geo_0 (p : ℝ) : geom p 0 = (1) / 2 := by
  rw [geom_law p 0]
  norm_num [conv, sum_range_succ, d, phi]

theorem geo_1 (p : ℝ) : geom p 1 = (8 + 3*p) / 12 := by
  rw [geom_law p 1]
  norm_num [conv, sum_range_succ, d, phi, geo_0]
  ring

theorem geo_2 (p : ℝ) : geom p 2 = (6 + 4*p + 1*p^2) / 8 := by
  rw [geom_law p 2]
  norm_num [conv, sum_range_succ, d, phi, geo_0, geo_1]
  ring

theorem geo_3 (p : ℝ) : geom p 3 = (576 + 520*p + 240*p^2 + 45*p^3) / 720 := by
  rw [geom_law p 3]
  norm_num [conv, sum_range_succ, d, phi, geo_0, geo_1, geo_2]
  ring

theorem geo_4 (p : ℝ) : geom p 4 = (240 + 264*p + 170*p^2 + 60*p^3 + 9*p^4) / 288 := by
  rw [geom_law p 4]
  norm_num [conv, sum_range_succ, d, phi, geo_0, geo_1, geo_2, geo_3]
  ring

theorem geo_5 (p : ℝ) : geom p 5 = (51840 + 65772*p + 52864*p^2 + 26460*p^3 + 7560*p^4 + 945*p^5) / 60480 := by
  rw [geom_law p 5]
  norm_num [conv, sum_range_succ, d, phi, geo_0, geo_1, geo_2, geo_3, geo_4]
  ring

theorem geo_6 (p : ℝ) : geom p 6 = (15120 + 21408*p + 20244*p^2 + 12824*p^3 + 5250*p^4 + 1260*p^5 + 135*p^6) / 17280 := by
  rw [geom_law p 6]
  norm_num [conv, sum_range_succ, d, phi, geo_0, geo_1, geo_2, geo_3, geo_4, geo_5]
  ring

theorem geo_7 (p : ℝ) : geom p 7 = (3225600 + 4987008*p + 5351040*p^2 + 4035920*p^3 + 2110080*p^4 + 730800*p^5 + 151200*p^6 + 14175*p^7) / 3628800 := by
  rw [geom_law p 7]
  norm_num [conv, sum_range_succ, d, phi, geo_0, geo_1, geo_2, geo_3, geo_4, geo_5, geo_6]
  ring

end ForestPeak
