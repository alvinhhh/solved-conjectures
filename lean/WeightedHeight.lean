import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace BinomialRows.Weighted

open Finset

variable {ι : Type*} [Fintype ι]

private theorem excess_succ (h : ι → ℕ) (u m : ℕ) :
    (∑ i, min (m + 1) (h i - u)) =
      (∑ i, min m (h i - u)) + (univ.filter (fun i => u + m < h i)).card := by
  rw [card_eq_sum_ones, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split <;> omega

/-- Keep the unspent part of the geometric bound after the first m levels. -/
private theorem excess_scaled (h : ι → ℕ) (u : ℕ)
    (hh : ∀ t : ℕ, (univ.filter (fun i => t < h i)).card * 2 ^ t ≤ Fintype.card ι * 2 ^ u)
    (m : ℕ) :
    (∑ i, min m (h i - u)) * 2 ^ (u + m) + 2 * (Fintype.card ι * 2 ^ u) ≤
      2 * Fintype.card ι * 2 ^ (u + m) := by
  induction m with
  | zero => simp [Nat.mul_assoc]
  | succ m ih =>
    have ht := hh (u + m)
    have hd : 2 ^ (u + (m + 1)) = 2 ^ (u + m) + 2 ^ (u + m) := by
      rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_two]
    rw [excess_succ, hd, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    omega

/-- A dyadic bound on each upper tail controls the total height. -/
theorem height_sum (h : ι → ℕ) (u : ℕ)
    (hh : ∀ t : ℕ, (univ.filter (fun i => t < h i)).card * 2 ^ t ≤ Fintype.card ι * 2 ^ u) :
    (∑ i, h i) ≤ (u + 2) * Fintype.card ι := by
  let m := ∑ i, h i
  have he : (∑ i, min m (h i - u)) ≤ 2 * Fintype.card ι := by
    have hp : 0 < 2 ^ (u + m) := Nat.pow_pos_iff.mpr (Or.inl (by decide))
    apply Nat.le_of_mul_le_mul_right _ hp
    exact (Nat.le_add_right _ _).trans (excess_scaled h u hh m)
  calc
    _ ≤ ∑ i, (u + min m (h i - u)) := by
      refine sum_le_sum fun i hi => ?_
      have hi' : h i ≤ m := single_le_sum (f := h) (fun _ _ => Nat.zero_le _) hi
      omega
    _ = u * Fintype.card ι + ∑ i, min m (h i - u) := by
      rw [sum_add_distrib, sum_const, card_univ, Nat.nsmul_eq_mul, Nat.mul_comm _ u]
    _ ≤ _ := by rw [Nat.add_mul]; exact Nat.add_le_add_left he _

end BinomialRows.Weighted
