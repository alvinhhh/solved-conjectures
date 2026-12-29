import QutritIntervals
import QutritBounds

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Qutrit
open scoped ComplexOrder

set_option maxHeartbeats 1000000 in
theorem perturbed_left :
    (mat (4194304 / 4398046511105) (4398046511103 / 4398046511105)).PosDef ∧
    (1010930747398746462 / 10^18) ≤ entropy (mat (4194304 / 4398046511105) (4398046511103 / 4398046511105)) := by
  have h := isolate (u := (4194304 / 4398046511105)) (v := (4398046511103 / 4398046511105))
    (a := (166245158123925170 / 10^18)) (b := (166245158123925171 / 10^18))
    (c := (333309385150784393 / 10^18)) (d := (333309385150784394 / 10^18))
    (e := (500445456725290436 / 10^18)) (f := (500445456725290437 / 10^18))
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [poly]) (by norm_num [poly])
    (by norm_num [poly]) (by norm_num [poly])
    (by norm_num [poly]) (by norm_num [poly])
  obtain ⟨hp, x, hx, y, hy, z, hz, he⟩ := h
  refine ⟨hp, ?_⟩
  rw [he]
  have hx' := entropy_lower (L := (298292311366340710 / 10^18)) hx
    (by norm_num) (by norm_num) (d := 6) (by norm_num) log_six_box.1
    (by norm_num) (by norm_num) (by norm_num [correction])
  have hy' := entropy_lower (L := (366201733777318862 / 10^18)) hy
    (by norm_num) (by norm_num) (d := 3) (by norm_num) log_three_box.1
    (by norm_num) (by norm_num) (by norm_num [correction])
  have hz' := entropy_lower (L := (346436702255086890 / 10^18)) hz
    (by norm_num) (by norm_num) (d := 2) (by norm_num) log_two_box.1
    (by norm_num) (by norm_num) (by norm_num [correction])
  have hb := add_le_add (add_le_add hx' hy') hz'
  exact le_trans (by norm_num) hb

set_option maxHeartbeats 1000000 in
theorem perturbed_right :
    (mat (-4194304 / 4398046511105) (-4398046511103 / 4398046511105)).PosDef ∧
    (1010923860000860237 / 10^18) ≤ entropy (mat (-4194304 / 4398046511105) (-4398046511103 / 4398046511105)) := by
  have h := isolate (u := (-4194304 / 4398046511105)) (v := (-4398046511103 / 4398046511105))
    (a := (166221249569040262 / 10^18)) (b := (166221249569040263 / 10^18))
    (c := (333357281527261341 / 10^18)) (d := (333357281527261342 / 10^18))
    (e := (500421468903698396 / 10^18)) (f := (500421468903698397 / 10^18))
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [poly]) (by norm_num [poly])
    (by norm_num [poly]) (by norm_num [poly])
    (by norm_num [poly]) (by norm_num [poly])
  obtain ⟨hp, x, hx, y, hy, z, hz, he⟩ := h
  refine ⟨hp, ?_⟩
  rw [he]
  have hx' := entropy_lower (L := (298273319279776967 / 10^18)) hx
    (by norm_num) (by norm_num) (d := 6) (by norm_num) log_six_box.1
    (by norm_num) (by norm_num) (by norm_num [correction])
  have hy' := entropy_lower (L := (366206456948662550 / 10^18)) hy
    (by norm_num) (by norm_num) (d := 3) (by norm_num) log_three_box.1
    (by norm_num) (by norm_num) (by norm_num [correction])
  have hz' := entropy_lower (L := (346444083772420720 / 10^18)) hz
    (by norm_num) (by norm_num) (d := 2) (by norm_num) log_two_box.1
    (by norm_num) (by norm_num) (by norm_num [correction])
  have hb := add_le_add (add_le_add hx' hy') hz'
  exact le_trans (by norm_num) hb

end Qutrit
