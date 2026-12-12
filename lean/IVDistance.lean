import IVDefs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Inverse
open Finset SSI

variable {α : Type} [DecidableEq α] [Fintype α]

-- The total discrepancies at the first voter, the second voter, and the
-- pair are each controlled by one half of the sum of absolute differences.
theorem discrepancies {a b : α} (hab : a ≠ b) {p : α → ℝ} (hs : ∑ i, p i = 1) :
    3/4 - p a ≤ distance a b p / 2 ∧ 1/4 - p b ≤ distance a b p / 2 ∧
    1 - p a - p b ≤ distance a b p / 2 := by
  let U := (univ.erase a).erase b
  have split_sum (f : α → ℝ) : ∑ i, f i = f a + f b + ∑ i ∈ U, f i := by
    have ha := sum_erase_add univ f (mem_univ a)
    have hb := sum_erase_add (univ.erase a) f (show b ∈ univ.erase a by simp [hab.symm])
    unfold U
    linarith only [ha,hb]
  have tail : ∑ i ∈ U, p i ≤ ∑ i ∈ U, |p i - target a b i| := by
    apply sum_le_sum
    intro i hi
    obtain ⟨hib,h'⟩ := mem_erase.mp hi
    have hia := (mem_erase.mp h').1
    simp only [target, ite_eq_right hia, ite_eq_right hib, sub_zero]
    exact le_abs_self _
  rw [split_sum] at hs
  unfold distance
  rw [split_sum, show target a b a = 3/4 by simp [target],
    show target a b b = 1/4 by simp [target,hab.symm]]
  have na := neg_le_abs (p a - 3/4)
  have nb := neg_le_abs (p b - 1/4)
  have pa := le_abs_self (p a - 3/4)
  have pb := le_abs_self (p b - 1/4)
  exact ⟨by linarith only [hs,tail,na,pb], by linarith only [hs,tail,pa,nb],
    by linarith only [hs,tail,na,nb]⟩

private theorem raw_pair {a b : α} (hab : a ≠ b) {v : Game α} (h : Simple v)
    (hu : (univ : Finset α) = {a,b}) : raw v a = (v {a} + 1 - v {b}) / 2 := by
  have he : (univ.erase a) = insert b ∅ := by
    rw [hu, erase_insert (by simp [hab])]
    rfl
  have hall : v (insert a (insert b ∅)) = 1 := by
    change v {a,b} = 1
    rw [← hu]
    exact h.2.2.2
  change avg (fun _ => 1/2) (diff a v) = _
  rw [avg_diff, he, sum_powerset_insert (by simp)]
  simp only [powerset_empty, sum_singleton, mass, prod_insert (notMem_empty b),
    notMem_empty, ite_false, mem_insert_self, ite_true, prod_empty, h.2.2.1, hall]
  change (1 - 1/2) * 1 * (v {a} - 0) + 1/2 * 1 * (1 - v {b}) = _
  ring

theorem two_voters {a b : α} (hab : a ≠ b) {v : Game α} (h : Simple v)
    (hn : Fintype.card α = 2) : 1/2 ≤ distance a b (bz v) := by
  have hu : (univ : Finset α) = {a,b} := by
    symm
    exact eq_of_subset_of_card_le (subset_univ _) (by simp [hab,hn])
  have ha := raw_pair hab h hu
  have hb := raw_pair hab.symm h (by rw [hu, pair_comm])
  unfold distance bz
  rw [hu, sum_insert (by simp [hab]), sum_singleton,
    sum_insert (by simp [hab]), sum_singleton, ha, hb]
  rcases h.2.1 {a} with h₁ | h₁ <;> rcases h.2.1 {b} with h₂ | h₂ <;>
    norm_num [h₁,h₂,target,hab.symm]

end Inverse

#print axioms Inverse.discrepancies
#print axioms Inverse.two_voters
