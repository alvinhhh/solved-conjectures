import IVDefs

namespace Inverse
open Finset SSI

variable {α : Type} [DecidableEq α] {U : Finset α} {i : α}

-- Conditioning on bit i
theorem curve_insert (hi : i ∉ U) (f : Game α) (t : ℝ) :
  curve (insert i U) f t =
    (1-t) * curve U f t + t * curve U (fun S => f (insert i S)) t := by
  unfold curve
  rw [mass_pair _ hi, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  ring

private theorem curve_diff_insert (hi : i ∉ U) (f : Game α) :
    curve (insert i U) (diff i f) (1/2) =
      curve U (fun S => f (insert i S)) (1/2) - curve U f (1/2) := by
  unfold curve
  rw [mass_pair _ hi, ← sum_sub_distrib]
  refine sum_congr rfl fun S hS => ?_
  have hiS : i ∉ S := fun h => hi (mem_powerset.mp hS h)
  simp only [diff, erase_eq_of_notMem hiS, erase_insert hiS, insert_idem]
  ring

theorem split_influence (hi : i ∉ U) (f : Game α) :
  influence (insert i U) f =
    curve U (fun S => f (insert i S)) (1/2) - curve U f (1/2) +
      (influence U f + influence U (fun S => f (insert i S)))/2 := by
  unfold influence
  rw [sum_insert hi, curve_diff_insert hi, ← sum_add_distrib]
  simp only [div_eq_mul_inv, sum_mul]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
  have hdiff : (fun S => diff j f (insert i S)) = diff j (fun S => f (insert i S)) := by
    funext S
    simp only [diff, erase_insert_of_ne hij, insert_comm j i]
  rw [curve_insert hi, hdiff]
  ring

theorem curve_grid (U : Finset α) {f : Game α} (hf : Binary f) :
  Grid U.card (curve U f (1/2)) := by
  induction U using Finset.induction_on generalizing f with
  | empty =>
    rcases hf ∅ with h | h
    · exact ⟨0, by simp [curve, mass, h]⟩
    · exact ⟨1, by simp [curve, mass, h]⟩
  | @insert i U hi ih =>
    obtain ⟨a, ha⟩ := ih hf
    obtain ⟨b, hb⟩ := ih (f := fun S => f (insert i S)) (fun S => hf (insert i S))
    refine ⟨a + b, ?_⟩
    rw [curve_insert hi, card_insert_of_notMem hi, pow_succ, Int.cast_add, ← ha, ← hb]
    ring

theorem raw_grid [Fintype α] {f : Game α} (hf : Binary f) (a : α) :
  Grid (Fintype.card α - 1) (raw f a) := by
  have hd := curve_diff_insert (notMem_erase a univ) f
  rw [insert_erase (mem_univ a)] at hd
  obtain ⟨b, hb⟩ := curve_grid (univ.erase a) (f := fun S => f (insert a S))
    (fun S => hf (insert a S))
  obtain ⟨c, hc⟩ := curve_grid (univ.erase a) hf
  rw [card_erase_of_mem (mem_univ a), card_univ] at hb hc
  refine ⟨b - c, ?_⟩
  rw [raw, hd, sub_mul, hb, hc, Int.cast_sub]

end Inverse

#print axioms Inverse.curve_insert
#print axioms Inverse.split_influence
#print axioms Inverse.curve_grid
#print axioms Inverse.raw_grid
