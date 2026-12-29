import QutritIntervals
import QutritBounds

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Qutrit
open scoped ComplexOrder

set_option maxHeartbeats 1000000 in
theorem left_positive :
    (mat 1 0).PosDef := by
  have h := isolate (u := 1) (v := 0)
    (a := (116 / 10^3)) (b := (117 / 10^3))
    (c := (368 / 10^3)) (d := (369 / 10^3))
    (e := (514 / 10^3)) (f := (515 / 10^3))
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [poly]) (by norm_num [poly])
    (by norm_num [poly]) (by norm_num [poly])
    (by norm_num [poly]) (by norm_num [poly])
  exact h.1

set_option maxHeartbeats 1000000 in
theorem right_positive :
    (mat (-1) 0).PosDef := by
  have h := isolate (u := (-1)) (v := 0)
    (a := (188 / 10^3)) (b := (189 / 10^3))
    (c := (301 / 10^3)) (d := (302 / 10^3))
    (e := (509 / 10^3)) (f := (510 / 10^3))
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [poly]) (by norm_num [poly])
    (by norm_num [poly]) (by norm_num [poly])
    (by norm_num [poly]) (by norm_num [poly])
  exact h.1

end Qutrit
