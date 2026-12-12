import SSIDefs
import PivotOrders
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SSI
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]

omit [Fintype α] in
private theorem plus_voter (w : α → ℝ) {i : α} {S : Finset α} (h : i ∉ S) :
    W w (insert i S) = W w S + w i := by
  rw [W, W, sum_insert h, add_comm]

/-- The factorial formula is the literal uniform average over all labelled orders. -/
theorem order_bridge (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (q : ℝ) (i : α) :
    phi (V false w q) i =
      (GLT.orderMean i (fun S =>
        if W w S < q ∧ q ≤ W w S + w i then 1 else 0) : ℝ) := by
  rw [GLT.order_mean, Rat.cast_sum, phi]
  refine sum_congr rfl fun S hS => ?_
  have hi : i ∉ S := fun h => notMem_erase i univ (mem_powerset.mp hS h)
  simp only [V, test, Bool.false_eq_true, ↓reduceIte, plus_voter w hi, coeff,
    Rat.cast_div, Rat.cast_mul, Rat.cast_natCast]
  by_cases h : q ≤ W w S
  · have hg := le_trans h (le_add_of_nonneg_right (hw i))
    simp [h, hg, not_lt.mpr h]
  · by_cases hg : q ≤ W w S + w i
    · simp [h, hg, lt_of_not_ge h]
    · simp [h, hg]

private theorem complementary (w : α → ℝ) (h1 : W w univ = 1) (i : α)
    {S : Finset α} (hS : S ⊆ univ.erase i) :
    W w ((univ.erase i) \ S) + W w S + w i = 1 := by
  rw [W, W, sum_sdiff hS, sum_erase_add _ _ (mem_univ i)]
  exact h1

/-- Reversing an order complements the quota and exchanges the two tie rules. -/
theorem dual (w : α → ℝ) (h1 : W w univ = 1) (q : ℝ) (i : α) :
    phi (V false w q) i = phi (V true w (1-q)) i := by
  unfold phi
  refine sum_bij' (fun S _ => (univ.erase i) \ S) (fun S _ => (univ.erase i) \ S)
    (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)) ?_
  intro S hS
  have hs := mem_powerset.mp hS
  have hi : i ∉ S := fun h => notMem_erase i univ (hs h)
  have hj : i ∉ (univ.erase i) \ S := fun h => notMem_erase i univ (mem_sdiff.mp h).1
  have hsize := card_le_card hs
  rw [card_erase_of_mem (mem_univ i), card_univ] at hsize
  have hc : coeff (Fintype.card α) (((univ.erase i) \ S).card) =
      coeff (Fintype.card α) S.card := by
    rw [card_sdiff_of_subset hs, card_erase_of_mem (mem_univ i), card_univ, coeff, coeff,
      Nat.sub_sub_self hsize, mul_comm]
  have ht := complementary w h1 i hs
  have ha : 1 - q < W w ((univ.erase i) \ S) ↔ ¬ q ≤ W w S + w i := by
    constructor <;> intro h <;> linarith
  have hb : 1 - q < W w ((univ.erase i) \ S) + w i ↔ ¬ q ≤ W w S := by
    constructor <;> intro h <;> linarith
  rw [hc]
  congr 1
  simp only [V, test, Bool.false_eq_true, ↓reduceIte, plus_voter w hi, plus_voter w hj,
    ha, hb, ite_not]
  split_ifs <;> ring

end SSI

#print axioms SSI.order_bridge
#print axioms SSI.dual
