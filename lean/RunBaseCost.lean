import RunCosts
import RunWindowEstimate
import Mathlib.Algebra.BigOperators.Intervals

/-! The capped sum and the final polynomial bound for lengths at least 33. -/
namespace RunLength
open Finset

/-- The odd weights sum to a square, with one extra unit at distance one. -/
private theorem odd_weights (k : ℕ) :
    (∑ d ∈ Ico 1 (k+2), max 2 (2*d-1)) = (k+1)^2 + 1 := by
  induction k with
  | zero =>
    rw [show 0+2 = 1+1 by rfl, Nat.Ico_succ_singleton, sum_singleton]
    rfl
  | succ k ih =>
    rw [show k.succ+2 = k+2+1 by omega, sum_Ico_succ_top (by omega), ih,
      show max 2 (2*(k+2)-1) = 2*k+3 by omega]
    ring

theorem mark_cost (x r : ℕ) (hr : r ≤ 6) :
    markCost (33+7*x+r) = 213+106*x+7*r+13*x^2+2*x*r := by
  let n := 33+7*x+r
  have ht : threshold n = 7+2*x := by unfold threshold n; omega
  have low : (∑ d ∈ Ico 1 (x+4), charge n d) = (x+2+1)^2+1 := by
    refine Eq.trans ?_ (odd_weights (x+2))
    refine sum_congr rfl fun d hd => ?_
    have := mem_Ico.mp hd
    rw [charge, ht, min_eq_right (by omega)]
  have high : (∑ d ∈ Ico (x+4) n, charge n d) = (29+6*x+r)*(7+2*x) := by
    calc
      _ = ∑ _d ∈ Ico (x+4) n, (7+2*x) := by
        refine sum_congr rfl fun d hd => ?_
        have := mem_Ico.mp hd
        rw [charge, ht, min_eq_left (by omega)]
      _ = _ := by
        rw [sum_const, Nat.card_Ico, Nat.nsmul_eq_mul, show n-(x+4) = 29+6*x+r by omega]
  rw [markCost, ← sum_Ico_consecutive (charge n) (show 1 ≤ x+4 by omega)
    (show x+4 ≤ n by omega), low, high]
  ring

private theorem tail_identity (x r : ℕ) (hr : r ≤ 6) :
    1800*(33+7*x+r)^2 =
      3600*markCost (33+7*x+r) + excessCap x r + 180*windowCap (33+7*x+r)
        + 1711 + 2050*x + 979*x^2 + 1154*x*r + (149*r+344)*(6-r) := by
  apply Nat.add_right_cancel (m := (149*r+344)*r)
  rw [Nat.add_assoc _ ((149*r+344)*(6-r)) _, ← Nat.mul_add, Nat.sub_add_cancel hr,
    mark_cost x r hr, windowCap,
    show 33+7*x+r-3 + (33+7*x+r-9) = 54+14*x+2*r by omega,
    show 33+7*x+r-8 = 25+7*x+r by omega]
  simp only [excessCap, piece, Nat.reduceSub]
  ring

theorem tail_finish (x r : ℕ) (hr : r ≤ 6)
    (h : 3600 * overflowCost (33+7*x+r) ≤ excessCap x r) :
    20 * (markCost (33+7*x+r) + overflowCost (33+7*x+r)) + windowCap (33+7*x+r) <
      10 * (33+7*x+r)^2 := by
  have := tail_identity x r hr
  omega

end RunLength
