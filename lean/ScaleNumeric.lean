import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace VoteScale
open Finset

/-- Combine the capped-weight estimate and efficiency. -/
theorem proportion_bound (B S R : ℚ) (p : ℚ) (hb : 0 ≤ B) (hs : 0 ≤ S)
    (hr : 0 ≤ R) (hle : R ≤ B) (hp : p ≤ 1) (hc : (S+R)*p ≤ B+R) :
    (S+B)*p ≤ 2*B := by
  rcases le_or_gt S B with h | h
  · calc
      (S+B)*p ≤ (S+B)*1 := mul_le_mul_of_nonneg_left hp (add_nonneg hs hb)
      _ ≤ 2*B := by linarith
  · have hpos : 0 < S+R := add_pos_of_pos_of_nonneg (hb.trans_lt h) hr
    apply le_of_mul_le_mul_left _ hpos
    calc
      (S+R)*((S+B)*p) = (S+B)*((S+R)*p) := by ring
      _ ≤ (S+B)*(B+R) := mul_le_mul_of_nonneg_left hc (add_nonneg hs hb)
      _ ≤ (S+R)*(2*B) := by
        linarith only [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr h.le)]

/-- Capping all weights leaves the lower class unchanged and assigns
the upper class a common weight. -/
theorem class_sum {α : Type} [DecidableEq α] [Fintype α] (w : α → ℕ)
    (G : Finset α) (d : ℕ) (hG : ∀ i ∈ G, d ≤ w i) (hs : ∀ i ∉ G, w i ≤ d) :
    (∑ i, min (w i) d) = (∑ i ∈ Gᶜ, w i) + G.card * d := by
  rw [← sum_add_sum_compl G (fun i => min (w i) d), add_comm]
  congr 1
  · refine sum_congr rfl ?_
    intro i hi
    exact min_eq_left (hs i (mem_compl.mp hi))
  · calc
      _ = ∑ _i ∈ G, d := sum_congr rfl (fun i hi => min_eq_right (hG i hi))
      _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.cast_id]

theorem class_le {α : Type} [DecidableEq α] (w : α → ℕ) (G : Finset α) (d : ℕ)
    (hG : ∀ i ∈ G, d ≤ w i) : G.card * d ≤ ∑ i ∈ G, w i := by
  calc
    G.card * d = ∑ _i ∈ G, d := by rw [sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ ∑ i ∈ G, w i := sum_le_sum hG

#print axioms proportion_bound
#print axioms class_sum
#print axioms class_le
end VoteScale
