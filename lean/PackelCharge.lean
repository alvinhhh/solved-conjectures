import PackelDefs
import PackelRow

namespace Packel
open Finset
variable {α : Type} [DecidableEq α]

private theorem exact_valid (w : α → ℕ) (m T : ℕ) (S : Finset α)
    (hw : ∀ i, 0 < w i) (hx : 0 < need w T S) (hm : need w T S ≤ m) :
    valid w m T S := by
  refine ⟨hm, ?_, Or.inr ?_, ?_⟩
  · unfold need at *
    omega
  · unfold need at *
    omega
  · intro i hi
    have hsum := sum_erase_add _ w hi
    have hp := hw i
    unfold need at *
    omega

/-- Pair each marked subset not containing i with its enlargement by i.
The charge for i can be paid from the unit contributions of the two sets. -/
theorem charge_pair (w : α → ℕ) (m T d : ℕ) (hw : ∀ i, 0 < w i)
    (hd : d ≤ m) (hb : ∀ i, w i + d ≤ m)
    (i : α) (S : Finset α) (hi : i ∉ S) :
    (d:ℚ) * mass w m T (insert i S) ≤
      2 * (units w m T S + units w m T (insert i S)) := by
  have hs := units_nonneg w m T S
  have hiu := units_nonneg w m T (insert i S)
  by_cases hv : valid w m T (insert i S)
  · by_cases h : 2 * need w T (insert i S) < d
    · have hdel := hv.2.2.2 i (mem_insert_self i S)
      rw [erase_insert hi] at hdel
      have hlo : need w T (insert i S) < need w T S := by
        unfold need at *
        omega
      have hhi : need w T S + need w T (insert i S) < m := by
        have hsum := hv.2.1
        rw [sum_insert hi] at hsum
        have hbound := hb i
        unfold need at *
        omega
      have hv' := exact_valid w m T S hw (by omega) (by omega)
      have hrow := row_bound m d S.card _ _ hd h hlo hhi
      refine le_trans (b := 2 * units w m T S) ?_ (by linarith)
      unfold units mass count
      rw [ite_eq_left hv, ite_eq_left hv', card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      exact hrow
    · have hle : (d:ℚ) ≤ 2 * (need w T (insert i S) : ℚ) := by
        exact_mod_cast le_of_not_gt h
      have hmul := mul_le_mul_of_nonneg_right hle (mass_nonneg w m T (insert i S))
      unfold units at *
      linarith
  · have he : mass w m T (insert i S) = 0 := by simp [mass, count, hv]
    rw [he, mul_zero]
    linarith

#print axioms Packel.charge_pair
end Packel
