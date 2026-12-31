import RecordIndex4
import RecordIndex6
import RecordIndex7
import RecordIndex8
import RecordIndex9

/-! Each difference is a polynomial with strictly positive coefficients. -/
noncomputable section
open Finset
namespace ForestPeak

theorem strict_2 {p : ℝ} (hp : 0 < p) : StrictAt p 2 := by
  unfold StrictAt
  rw [show (2 : ℕ)-1 = 1 by decide, show (2 : ℕ)+1 = 3 by decide,
      normal_1, normal_2, normal_3]
  rw [← sub_pos]
  have e : 0 < (47 + 137*p + 234*p^2 + 144*p^3) / 24 := by positivity
  convert e using 1
  norm_num
  ring

theorem strict_3 {p : ℝ} (hp : 0 < p) : StrictAt p 3 := by
  unfold StrictAt
  rw [show (3 : ℕ)-1 = 2 by decide, show (3 : ℕ)+1 = 4 by decide,
      normal_2, normal_3, normal_4]
  rw [← sub_pos]
  have e : 0 < (1579 + 12160*p + 48651*p^2 + 92286*p^3 + 80136*p^4 + 25920*p^5) / 576 := by positivity
  convert e using 1
  norm_num
  ring

theorem strict_4 {p : ℝ} (hp : 0 < p) : StrictAt p 4 := by
  unfold StrictAt
  rw [show (4 : ℕ)-1 = 3 by decide, show (4 : ℕ)+1 = 5 by decide,
      normal_3, normal_4, normal_5]
  rw [← sub_pos]
  have e : 0 < (464971 + 6687009*p + 45361283*p^2 + 154755015*p^3 + 287800890*p^4 + 298393920*p^5 + 162496800*p^6 + 36288000*p^7) / 138240 := by positivity
  convert e using 1
  norm_num
  ring

theorem strict_5 {p : ℝ} (hp : 0 < p) : StrictAt p 5 := by
  unfold StrictAt
  rw [show (5 : ℕ)-1 = 4 by decide, show (5 : ℕ)+1 = 6 by decide,
      normal_4, normal_5, normal_6]
  rw [← sub_pos]
  have e : 0 < (128037949 + 2941740424*p + 29389257050*p^2 + 150677959760*p^3 + 447950367045*p^4 + 822147742200*p^5 + 948571555140*p^6 + 671601358800*p^7 + 267052464000*p^8 + 45722880000*p^9) / 33177600 := by positivity
  convert e using 1
  norm_num
  ring

theorem strict_6 {p : ℝ} (hp : 0 < p) : StrictAt p 6 := by
  unfold StrictAt
  rw [show (6 : ℕ)-1 = 5 by decide, show (6 : ℕ)+1 = 7 by decide,
      normal_5, normal_6, normal_7]
  rw [← sub_pos]
  have e : 0 < (71208437297 + 2385369824471*p + 32369593218892*p^2 + 227145628290910*p^3 + 952848530006661*p^4 + 2583259908843159*p^5 + 4706409337739046*p^6 + 5834778368236020*p^7 + 4866196629783384*p^8 + 2616737661558720*p^9 + 820481078592000*p^10 + 114069441024000*p^11) / 16721510400 := by positivity
  convert e using 1
  norm_num
  ring

theorem strict_7 {p : ℝ} (hp : 0 < p) : StrictAt p 7 := by
  unfold StrictAt
  rw [show (7 : ℕ)-1 = 6 by decide, show (7 : ℕ)+1 = 8 by decide,
      normal_6, normal_7, normal_8]
  rw [← sub_pos]
  have e : 0 < (38636933993263 + 1775848418689608*p + 31042961939416189*p^2 + 281312051145397062*p^3 + 1551148084295296501*p^4 + 5671472680844108292*p^5 + 14424472491460069059*p^6 + 26169908246700466374*p^7 + 34170722268511167612*p^8 + 31920468082969751208*p^9 + 20837308210367505696*p^10 + 9035861763791552256*p^11 + 2340106445478574080*p^12 + 274040425116057600*p^13) / 8427641241600 := by positivity
  convert e using 1
  norm_num
  ring

theorem strict_8 {p : ℝ} (hp : 0 < p) : StrictAt p 8 := by
  unfold StrictAt
  rw [show (8 : ℕ)-1 = 7 by decide, show (8 : ℕ)+1 = 9 by decide,
      normal_7, normal_8, normal_9]
  rw [← sub_pos]
  have e : 0 < (19637200020031579 + 1185643088210612353*p + 25714157057828577877*p^2 + 289150145842604022385*p^3 + 2001032036555405880847*p^4 + 9333539494810354398463*p^5 + 30924468365420764233279*p^6 + 75079407326687433365931*p^7 + 135881736024871892020410*p^8 + 184529244170404617516900*p^9 + 187425723470450518032840*p^10 + 140368784375212097806080*p^11 + 75269368921791663780480*p^12 + 27351332948528183347200*p^13 + 6035300152912622592000*p^14 + 610718661687214080000*p^15) / 4045267795968000 := by positivity
  convert e using 1
  norm_num
  ring

end ForestPeak
