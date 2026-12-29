import QutritIntervals
import QutritBounds

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Qutrit
open scoped ComplexOrder

set_option maxHeartbeats 1000000 in
theorem midpoint_left :
    (mat 0 1).PosDef ∧
    entropy (mat 0 1) ≤ (1010930774958659970 / 10^18) := by
  have h := isolate (u := 0) (v := 1)
    (a := (166245197712985088 / 10^18)) (b := (166245197712985089 / 10^18))
    (c := (333309345614550771 / 10^18)) (d := (333309345614550772 / 10^18))
    (e := (500445456672464139 / 10^18)) (f := (500445456672464140 / 10^18))
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [poly]) (by norm_num [poly])
    (by norm_num [poly]) (by norm_num [poly])
    (by norm_num [poly]) (by norm_num [poly])
  obtain ⟨hp, x, hx, y, hy, z, hz, he⟩ := h
  refine ⟨hp, ?_⟩
  rw [he]
  have hx' := entropy_upper (U := (298292342811598655 / 10^18)) hx
    (by norm_num) (by norm_num) (d := 6) (by norm_num) log_six_box.2
    (by norm_num) (by norm_num) (by norm_num [correction])
  have hy' := entropy_upper (U := (366201729875717476 / 10^18)) hy
    (by norm_num) (by norm_num) (d := 3) (by norm_num) log_three_box.2
    (by norm_num) (by norm_num) (by norm_num [correction])
  have hz' := entropy_upper (U := (346436702271343839 / 10^18)) hz
    (by norm_num) (by norm_num) (d := 2) (by norm_num) log_two_box.2
    (by norm_num) (by norm_num) (by norm_num [correction])
  have hb := add_le_add (add_le_add hx' hy') hz'
  exact le_trans hb (by norm_num)

set_option maxHeartbeats 1000000 in
theorem midpoint_right :
    (mat 0 (-1)).PosDef ∧
    entropy (mat 0 (-1)) ≤ (1010923832440612475 / 10^18) := by
  have h := isolate (u := 0) (v := (-1))
    (a := (166221209994202526 / 10^18)) (b := (166221209994202527 / 10^18))
    (c := (333357321052115895 / 10^18)) (d := (333357321052115896 / 10^18))
    (e := (500421468953681577 / 10^18)) (f := (500421468953681578 / 10^18))
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [poly]) (by norm_num [poly])
    (by norm_num [poly]) (by norm_num [poly])
    (by norm_num [poly]) (by norm_num [poly])
  obtain ⟨hp, x, hx, y, hy, z, hz, he⟩ := h
  refine ⟨hp, ?_⟩
  rw [he]
  have hx' := entropy_upper (U := (298273287840114307 / 10^18)) hx
    (by norm_num) (by norm_num) (d := 6) (by norm_num) log_six_box.2
    (by norm_num) (by norm_num) (by norm_num [correction])
  have hy' := entropy_upper (U := (366206460843457035 / 10^18)) hy
    (by norm_num) (by norm_num) (d := 3) (by norm_num) log_three_box.2
    (by norm_num) (by norm_num) (by norm_num [correction])
  have hz' := entropy_upper (U := (346444083757041133 / 10^18)) hz
    (by norm_num) (by norm_num) (d := 2) (by norm_num) log_two_box.2
    (by norm_num) (by norm_num) (by norm_num [correction])
  have hb := add_le_add (add_le_add hx' hy') hz'
  exact le_trans hb (by norm_num)

end Qutrit
