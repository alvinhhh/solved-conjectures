import ScaleFlow
import ScaleEdge
import ScalePower
import PivotOrders

namespace VoteScale
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]

/-- Total weight after replacing every weight greater than d by d. -/
def capped (w : α → ℕ) (d : ℕ) : ℕ := ∑ j, min (w j) d

/-- An individual power bound with a common cap on all voters' weights. -/
theorem individual (w : α → ℕ) (d T : ℕ) (i : α) (hd : 0 < d) (hi : d ≤ w i) :
    (capped w d : ℚ) * index w T i ≤ (w i : ℚ) - 1 + d := by
  let U := univ.erase i
  let A := fun S : Finset α => hit (w i) T (∑ j ∈ S, w j)
  let P := fun S : Finset α => pot U.card (w i) d T S.card (∑ j ∈ S, w j)
  let v := fun j : α => ((min (w j) d : ℕ) : ℚ)
  have hb := lt_of_lt_of_le hd hi
  have hn : U.card + 1 = Fintype.card α := by
    simpa only [U, card_univ] using card_erase_add_one (mem_univ i)
  have hc : (capped w d : ℚ) = (∑ j ∈ U, v j) + d := by
    unfold capped
    rw [← sum_erase_add univ (fun j => min (w j) d) (mem_univ i), min_eq_right hi,
      Nat.cast_add, Nat.cast_sum]
  have hindex : index w T i = ∑ S ∈ U.powerset,
      A S * S.card.factorial * (U.card - S.card).factorial / (U.card+1).factorial := by
    rw [index, GLT.order_mean, hn, show U.card = Fintype.card α - 1 by omega]
    rfl
  rw [hc, hindex]
  apply charge_flow U A P v d ((w i : ℚ) - 1 + d)
  · exact pot_zero _ _ _ _ _ _ hb
  · exact pot_top _ _ _ _ _ hb
  · intro S hs j hj hno
    have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hs, fun e => hno (e.symm ▸ hj)⟩)
    dsimp only [A, P, v]
    rw [sum_insert hno, card_insert_of_notMem hno]
    exact pot_edge _ _ _ _ _ _ _ _ hb hlt (min_le_left _ _) (min_le_right _ _)

#print axioms individual
end VoteScale
