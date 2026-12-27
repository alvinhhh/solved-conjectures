import HyperBase
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.Nat.Cast.Order.Ring

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace HyperMean
open Finset

private theorem fall_nat (n i : ℕ) : fall (n : ℝ) i = (n.descFactorial i : ℝ) := by
  induction i generalizing n with
  | zero => rw [fall, Nat.descFactorial_zero, Nat.cast_one]
  | succ i ih =>
    cases n with
    | zero => rw [fall, Nat.cast_zero, zero_mul, Nat.zero_descFactorial_succ, Nat.cast_zero]
    | succ n =>
      rw [fall, Nat.cast_succ, add_sub_cancel_right, ih, Nat.succ_descFactorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]

theorem fall_pos {n i : ℕ} (hi : i ≤ n) : 0 < fall (n : ℝ) i := by
  rw [fall_nat, Nat.cast_pos, Nat.descFactorial_pos]
  exact hi

theorem raw_div_fall {n k i j : ℕ} (hk : k ≤ n) (hi : i ≤ n) (hj : j ≤ i) :
    raw n k i j / fall n i =
      (∑ t ∈ range (j+1), (k.choose t : ℝ) * ((n-k).choose (i-t) : ℝ)) / (n.choose i : ℝ) := by
  have hci : 0 < (n.choose i : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hi)
  rw [div_eq_div_iff (fall_pos hi).ne' hci.ne', raw, sum_mul, sum_mul]
  refine sum_congr rfl fun t ht => ?_
  have hti : t ≤ i := (Nat.le_of_lt_succ (mem_range.mp ht)).trans hj
  rw [← Nat.cast_sub hk, fall_nat, fall_nat, fall_nat]
  simp only [Nat.descFactorial_eq_factorial_mul_choose, ← Nat.cast_mul]
  apply congrArg (fun m : ℕ => (m : ℝ))
  rw [← Nat.choose_mul_factorial_mul_factorial hti]
  ac_rfl

-- Count the intersection first, then partition the rest of the union.
private theorem pair_count {n k i t : ℕ} (htk : t ≤ k) :
    (k.choose t * (n-k).choose (i-t)) * n.choose k =
      n.choose t * ((n-t).choose ((k-t)+(i-t)) * ((k-t)+(i-t)).choose (k-t)) := by
  rw [Nat.mul_comm _ (n.choose k), ← Nat.mul_assoc, Nat.choose_mul htk, Nat.mul_assoc,
    Nat.choose_mul (Nat.le_add_right (k-t) (i-t)), Nat.add_sub_cancel_left,
    show n - t - (k - t) = n - k by omega]

theorem raw_div_fall_swap {n k i j : ℕ} (hk : k ≤ n) (hi : i ≤ n) (hj : j ≤ i) (hjk : j ≤ k) :
    raw n k i j / fall n i =
      (∑ t ∈ range (j+1), (i.choose t : ℝ) * ((n-i).choose (k-t) : ℝ)) / (n.choose k : ℝ) := by
  have hci : 0 < (n.choose i : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hi)
  have hck : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  rw [raw_div_fall hk hi hj, div_eq_div_iff hci.ne' hck.ne', sum_mul, sum_mul]
  refine sum_congr rfl fun t ht => ?_
  have htj : t ≤ j := Nat.le_of_lt_succ (mem_range.mp ht)
  simp only [← Nat.cast_mul]
  rw [pair_count (htj.trans hjk), pair_count (htj.trans hj),
    Nat.choose_symm_add (a := k-t) (b := i-t), Nat.add_comm (k-t) (i-t)]

#print axioms fall_pos
#print axioms raw_div_fall
#print axioms raw_div_fall_swap

end HyperMean
