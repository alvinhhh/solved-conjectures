import ParikhBlock
import ParikhRigid
import ParikhTurn

namespace ParikhDistance

open Letter

private theorem outer_length {u x y : ℕ} (hx : x = 1 ∨ x = 2)
    (h : y + u*x + 2*x = 2*u+5) : 0 < y ∧ y = 2*u+5 - (u+2)*x := by
  rcases hx with rfl | rfl <;> omega

private theorem sorted_block {w : Word} (hw : Plain w) (h : occ [c,b] w = 0) :
    w = run b (occ [b] w) ++ run c (occ [c] w) := by
  apply pair_full w hw.1 hw.2
  simpa [h] using reverse_pair w

theorem assemble {u : ℕ} (L R M T U : Word)
    (hL : Plain L) (hR : Plain R) (hM : Plain M) (hT : Plain T) (hU : Plain U)
    (h : Target u (2*u+5) (L ++ [a] ++ R ++ [d] ++ M ++ [a] ++ T ++ [d] ++ U))
    (hl : leftCost L R = 0) (hr : rightCost T U = 0) (hm : occ [b,c] M = 0)
    (hx : occ [b] M = u * occ [b] L) (hy : occ [c] M = u * occ [c] U)
    (hp : (occ [b] L = 1 ∧ occ [c] U = 2) ∨ (occ [b] L = 2 ∧ occ [c] U = 1)) :
    (L ++ [a] ++ R ++ [d] ++ M ++ [a] ++ T ++ [d] ++ U) =
      form u (2*u+5) (occ [b] L) (occ [c] U) := by
  obtain ⟨hb, hc, hb', hc'⟩ := margins L R M T U hL hR hM hT hU h
  rw [hx] at hb'
  rw [hy] at hc'
  obtain ⟨pb, lenR⟩ := outer_length (by omega) hb'
  obtain ⟨pc, lenT⟩ := outer_length (by omega) hc'
  unfold leftCost at hl
  unfold rightCost at hr
  obtain ⟨cbR, zL⟩ := Nat.add_eq_zero_iff.mp hl
  obtain ⟨cbT, zU⟩ := Nat.add_eq_zero_iff.mp hr
  have cl := (Nat.mul_eq_zero.mp zL).resolve_right (Nat.ne_of_gt pb)
  have bu := (Nat.mul_eq_zero.mp zU).resolve_right (Nat.ne_of_gt pc)
  have eL := sorted_block hL (vanish [c,b] (by simp) cl)
  have eU := sorted_block hU (vanish [c,b] (by simp) bu)
  have eR := sorted_block hR cbR
  have eT := sorted_block hT cbT
  have eM := pair_empty M hM.1 hM.2 hm
  simp [cl, run] at eL
  simp [bu, run] at eU
  rw [lenR, show occ [c] R = occ [c] U by omega] at eR
  rw [lenT, show occ [b] T = occ [b] L by omega] at eT
  rw [hx, hy] at eM
  conv_lhs => rw [eL, eU, eR, eM, eT]
  simp only [form, run, List.append_assoc]

end ParikhDistance
