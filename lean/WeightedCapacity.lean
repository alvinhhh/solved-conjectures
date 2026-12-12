import RowsProfiles
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Bounds

namespace BinomialRows.Weighted

open Finset

/-- Total degree obtained by allowing every count in the pattern profile. -/
def profile_degree (q k : ℕ) : ℕ :=
  ∑ j : Fin k, (j.val + 1) * q ^ (j.val + 1)

theorem capacity_bound (q k n r : ℕ) (h : n + 1 ≤ 2 ^ r) :
    capacity q k n ≤ (2 ^ profile_degree q k) ^ r := by
  rw [← Nat.pow_mul, Nat.mul_comm (profile_degree q k), Nat.pow_mul,
    profile_degree, ← prod_pow_eq_pow_sum]
  unfold capacity
  refine prod_le_prod fun j _ => ?_
  rw [Nat.pow_mul (2 ^ r)]
  apply Nat.pow_le_pow_left
  have hlt : n.choose (j.val + 1) < (n + 1) ^ (j.val + 1) :=
    (Nat.choose_le_pow _ _).trans_lt
      (Nat.pow_lt_pow_left (Nat.lt_succ_self n) j.val.succ_ne_zero)
  exact (Nat.succ_le_of_lt hlt).trans (Nat.pow_le_pow_left h _)

end BinomialRows.Weighted
