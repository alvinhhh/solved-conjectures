import ParikhAppend
import ParikhFlip
import Mathlib.Tactic.Linarith

/-! Reversed adjacent patterns determined by the target entries. -/
namespace ParikhDistance
open Letter

theorem reverse_pair (w : Word) :
    occ [b,c] w + occ [c,b] w = occ [b] w * occ [c] w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x <;> simp [occ_cons, Nat.add_mul, Nat.mul_add] <;> omega

private theorem pair_ab (w : Word) :
    occ [a,b] w + occ [b,a] w = occ [a] w * occ [b] w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x <;> simp [occ_cons, Nat.add_mul, Nat.mul_add] <;> omega

private theorem triple (w : Word) :
    occ [c,b,a] w + occ [a,b] w * occ [c] w =
      occ [a] w * occ [c,b] w + occ [a,b,c] w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have hab := pair_ab w
    have hbc := reverse_pair w
    cases x <;> simp [occ_cons, Nat.add_mul, Nat.mul_add] <;> omega

private theorem count_cb {u N : ℕ} {w : Word} (h : Target u N w) :
    occ [c,b] w = 2*(u+1)*(u+1) := by
  have he := reverse_pair w
  rw [h.nb, h.nc] at he
  exact Nat.add_left_cancel (he.trans h.nbc.symm)

private theorem count_cba {u N : ℕ} {w : Word} (h : Target u N w) :
    occ [c,b,a] w = 2*u*(u+1) := by
  have he := triple w
  rw [h.nab, h.nc, h.na, count_cb h] at he
  linarith only [he, h.nabc]

theorem reversed {u N : ℕ} {w : Word} (h : Target u N w) :
    occ [c,b] w = 2*(u+1)*(u+1) ∧ occ [c,b,a] w = 2*u*(u+1) ∧
    occ [d,c,b] w = 2*u*(u+1) := by
  refine ⟨count_cb h, count_cba h, ?_⟩
  have he := count_cba (flip_target h)
  rw [flip_occ] at he
  exact he

end ParikhDistance
