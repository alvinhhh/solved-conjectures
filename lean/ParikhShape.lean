import ParikhBlock
import ParikhCenter
import ParikhAlgebra
import ParikhTurn
import ParikhRigid

/-! Extract the four scalar equations determining the alternating-marker word. -/
namespace ParikhDistance
open Letter

private theorem cost_bound {u A H x r s t : ℕ} (hH : 1 ≤ H) (hs : 1 ≤ s)
    (hx : r + x + 2*A = 2*u+5) :
    2*u+5 ≤ 2*A + (t + s*r + H*x) := by
  have hr := Nat.mul_le_mul_right r hs
  have hm := Nat.mul_le_mul_right x hH
  rw [Nat.one_mul] at hr hm
  omega

theorem shape {u : ℕ} (hu : 1 ≤ u) (L R M T U : Word)
    (hL : Plain L) (hR : Plain R) (hM : Plain M) (hT : Plain T) (hU : Plain U)
    (h : Target u (2*u+5) (L ++ [a] ++ R ++ [d] ++ M ++ [a] ++ T ++ [d] ++ U)) :
    leftCost L R = 0 ∧ rightCost T U = 0 ∧ occ [b,c] M = 0 ∧
    occ [b] M = u * occ [b] L ∧ occ [c] M = u * occ [c] U ∧
    ((occ [b] L = 1 ∧ occ [c] U = 2) ∨ (occ [b] L = 2 ∧ occ [c] U = 1)) := by
  obtain ⟨ha,hh,hx,hy⟩ := margins L R M T U hL hR hM hT hU h
  obtain ⟨ht,hl,hr⟩ := reversed h
  rw [back_total, ←ha, ←hh] at ht
  rw [back_left L R M T U hL hR hM hT hU, ←hh] at hl
  rw [back_right L R M T U hL hR hM hT hU, ←ha] at hr
  have h11 := center L R M T U hL hR hM hT hU h
  have hmc : occ [c,b] M = 2*u*u := by
    have := reverse_pair M
    omega
  have h12 : leftCost L R + occ [c] U * occ [b] M + 2*occ [c,b] L = 2*u := by
    rw [hmc, Nat.mul_add, Nat.mul_one] at hl
    omega
  have h21 : rightCost T U + occ [b] L * occ [c] M + 2*occ [c,b] U = 2*u := by
    rw [hmc, Nat.mul_add, Nat.mul_one] at hr
    omega
  have h22 : occ [b] L * occ [c] U = 2 + occ [c,b] L + occ [c,b] U := by
    nlinarith only [ht,hmc,h12,h21]
  have hA : 1 ≤ occ [b] L := by
    by_contra h0
    rw [show occ [b] L = 0 by omega, Nat.zero_mul] at h22
    omega
  have hH : 1 ≤ occ [c] U := by
    by_contra h0
    rw [show occ [c] U = 0 by omega, Nat.mul_zero] at h22
    omega
  have hz : 0 < occ [c,b] L → 2*u+5 ≤
      2*occ [b] L + (leftCost L R + occ [c] U * occ [b] M) := by
    intro hz
    have hp : 1 ≤ occ [c] L := by
      have he := pair_le c b L
      by_contra h0
      rw [show occ [c] L = 0 by omega, Nat.zero_mul] at he
      omega
    exact cost_bound hH hp hx
  have hw : 0 < occ [c,b] U → 2*u+5 ≤
      2*occ [c] U + (rightCost T U + occ [b] L * occ [c] M) := by
    intro hw
    have hp : 1 ≤ occ [b] U := by
      have he := pair_le c b U
      by_contra h0
      rw [show occ [b] U = 0 by omega, Nat.mul_zero] at he
      omega
    exact cost_bound hA hp hy
  exact (rectangle hu hA hH h22 h12 h21 h11 hz hw).2.2

end ParikhDistance
