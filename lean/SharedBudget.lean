import SharedModel
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

namespace OrderCover

private theorem budgetPowers (r : ℕ) : 2*r ≤ 2^r ∧ r^2 ≤ 2*2^r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [pow_succ 2 r, show (r+1)^2 = r^2 + 2*r + 1 by ring]
    have hp : 0 < 2^r := Nat.pow_pos (by decide)
    constructor
    · by_cases hr : r = 0
      · subst r
        decide
      · omega
    · omega

private theorem budgetCoeff (D d r : ℕ) (hD : D ≤ d) (half : d ≤ 2*D) :
    (D-1+2*r)*(d+1) ≤ (d+4*r)*(D+1) := by
  have h : D*(d+1) ≤ d*(D+1) := by
    rw [Nat.mul_add, Nat.mul_add d, Nat.mul_comm D d]
    omega
  calc
    _ ≤ (D+2*r)*(d+1) := Nat.mul_le_mul_right _ (by omega)
    _ = D*(d+1) + 2*r*(d+1) := by ring
    _ ≤ d*(D+1) + 2*r*(2*(D+1)) :=
      Nat.add_le_add h (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring

theorem budget_log (d : ℕ) (hd : 5 ≤ d)
    (scale : ∀ a r : ℕ, (a+1)*2^r*M a ≤ (a+r+1)*M (a+r))
    (mono : ∀ a : ℕ, M (a+1) ≤ 2*M a) :
    let r := Nat.log 2 d
    r+3 ≤ d ∧ r^2 ≤ 2*d ∧ cost2 d r ≤ 2*(L d + 2^(d-1) + (2*r+2)*M d) := by
  let r := Nat.log 2 d
  let D := d-r
  have lo : 2^r ≤ d := Nat.pow_log_le_self 2 (by omega)
  have hi : d+1 ≤ 2^r*2 := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) d
  obtain ⟨hr, hs⟩ := budgetPowers r
  refine ⟨by omega, hs.trans (Nat.mul_le_mul_left 2 lo), ?_⟩
  have sum : D+r = d := by omega
  have sc := scale D r
  rw [sum] at sc
  have base : D*M D ≤ 2*M d := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^r from Nat.pow_pos (by decide))
    calc
      _ = D*2^r*M D := by ring
      _ ≤ (D+1)*2^r*M D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
      _ ≤ (d+1)*M d := sc
      _ ≤ (2^r*2)*M d := Nat.mul_le_mul_right _ hi
      _ = _ := by ring
  have middle : 2^r*((D-1+2*r)*M D) ≤ (d+4*r)*M d := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < D+1 from Nat.succ_pos D)
    calc
      _ = (D-1+2*r)*((D+1)*2^r*M D) := by ring
      _ ≤ (D-1+2*r)*((d+1)*M d) := Nat.mul_le_mul_left _ sc
      _ = (D-1+2*r)*(d+1)*M d := by ring
      _ ≤ (d+4*r)*(D+1)*M d :=
        Nat.mul_le_mul_right _ (budgetCoeff D d r (by omega) (by omega))
      _ = _ := by ring
  have main : d*M d ≤ 2*L d := by
    have m := mono (d-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at m
    unfold L
    exact (Nat.mul_le_mul_left d m).trans_eq (by ring)
  have tailPow : 2^r * 2^D = 2*2^(d-1) := by
    rw [← pow_add, Nat.add_comm r D, sum, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
  change 2*D*M D + 2^r*((D-1+2*r)*M D + 2^D) ≤ 2*(L d + 2^(d-1) + (2*r+2)*M d)
  rw [Nat.mul_add (2^r), tailPow, Nat.mul_assoc 2 D]
  calc
    _ ≤ 2*(2*M d) + ((d+4*r)*M d + 2*2^(d-1)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ base) (Nat.add_le_add_right middle _)
    _ = d*M d + (2*2^(d-1) + 2*(2*r+2)*M d) := by ring
    _ ≤ 2*L d + (2*2^(d-1) + 2*(2*r+2)*M d) := Nat.add_le_add_right main _
    _ = _ := by ring

end OrderCover
