import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum

namespace Kurz
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]

/-- Number of coalitions for which adding voter i reaches the quota. -/
def raw (w : α → ℕ) (T : ℕ) (i : α) : ℚ :=
  ∑ S ∈ (univ.erase i).powerset,
    if T ≤ (∑ a ∈ S, w a) + w i ∧ (∑ a ∈ S, w a) < T then 1 else 0

private theorem split_sets (i j : α) (hij : i ≠ j) (f : Finset α → ℚ) :
    (∑ S ∈ (univ.erase i).powerset, f S) =
      ∑ S ∈ ((univ.erase i).erase j).powerset, (f S + f (insert j S)) := by
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
  have he := sum_powerset_insert (notMem_erase j (univ.erase i)) f
  rw [insert_erase hj, ← sum_add_distrib] at he
  exact he

/-- Each coalition on which the two voters differ contributes twice to the
difference of their raw swing counts. -/
theorem raw_diff (w : α → ℕ) (T : ℕ) (i j : α) (hij : i ≠ j) (hw : w j ≤ w i) :
    raw w T i - raw w T j = 2 * ∑ S ∈ ((univ.erase i).erase j).powerset,
      (if (∑ a ∈ S, w a) + w j < T ∧ T ≤ (∑ a ∈ S, w a) + w i then (1 : ℚ) else 0) := by
  rw [raw, raw, split_sets i j hij, split_sets j i hij.symm,
    show (univ.erase j).erase i = (univ.erase i).erase j from erase_right_comm,
    ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro S hS
  have hs := mem_powerset.mp hS
  have hj : j ∉ S := fun h => notMem_erase _ _ (hs h)
  have hi : i ∉ S := fun h => notMem_erase _ _ (mem_erase.mp (hs h)).2
  rw [sum_insert hj, sum_insert hi]
  split_ifs <;> first | omega | norm_num

end Kurz
#print axioms Kurz.raw_diff
