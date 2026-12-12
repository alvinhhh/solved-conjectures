import PackelDefs

namespace Packel
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]

private theorem scale_sum {β : Type} [DecidableEq β] (a : ℚ) (s : Finset β) (f : β → ℚ) :
    a * ∑ b ∈ s, f b = ∑ b ∈ s, a * f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih => rw [sum_insert hb, sum_insert hb, mul_add, ih]

private theorem through_label (S : Finset α) (f : Finset α → ℚ) :
    (∑ j : α, if j ∈ S then f S else 0) = (S.card : ℚ) * f S := by
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]

theorem charge_sum (w : α → ℕ) (m T d : ℕ)
    (h : ∀ (i : α) (S : Finset α), i ∉ S →
      (d:ℚ) * mass w m T (insert i S) ≤ 2 * (units w m T S + units w m T (insert i S))) :
    (d:ℚ) * markedTotal w m T ≤ 2 * (Fintype.card α : ℚ) * unitTotal w m T := by
  have per (i : α) : (d:ℚ) * (∑ S ∈ (univ : Finset α).powerset,
      if i ∈ S then mass w m T S else 0) ≤ 2 * unitTotal w m T := by
    unfold unitTotal
    rw [← insert_erase (mem_univ i), sum_powerset_insert (notMem_erase _ _),
        sum_powerset_insert (notMem_erase _ _),
        ← sum_add_distrib, ← sum_add_distrib, scale_sum, scale_sum]
    apply sum_le_sum
    intro S hS
    have hi : i ∉ S := fun h' => notMem_erase _ _ (mem_powerset.mp hS h')
    simpa only [ite_eq_right hi, ite_eq_left (mem_insert_self i S), zero_add] using h i S hi
  have hs := sum_le_sum (s := univ) (fun i _ => per i)
  rw [← scale_sum, sum_comm, sum_const, card_univ, nsmul_eq_mul, mul_left_comm (Fintype.card α : ℚ) 2,
    ← mul_assoc 2] at hs
  simpa only [through_label, markedTotal] using hs

#print axioms charge_sum

theorem total_split (w : α → ℕ) (m T : ℕ) (ht : 0 < T) :
    groupsTotal w m T = markedTotal w m T + unitTotal w m T := by
  unfold groupsTotal markedTotal unitTotal units
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro S _
  rw [← add_mul, mass]
  have hp : 0 < (S.card : ℚ) + need w T S := by
    by_cases h : S = ∅
    · subst S
      simpa [need] using (show (0 : ℚ) < T by positivity)
    · have hc : 0 < S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
      positivity
  exact (mul_div_cancel₀ _ hp.ne').symm

#print axioms total_split
end Packel
