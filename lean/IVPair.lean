import IVSlices

namespace Inverse
open Finset SSI

variable {α : Type} [DecidableEq α] [Fintype α]

private theorem first_curve {a b : α} (hab : a ≠ b) (v : Game α) (t : ℝ) :
    let U := (univ.erase a).erase b
    curve univ (diff a v) t =
      (1-t) * (curve U (fun S => v (insert a S)) t - curve U v t) +
        t * (curve U (fun S => v (insert a (insert b S))) t -
          curve U (fun S => v (insert b S)) t) := by
  have h : curve univ (diff a v) t =
      curve (univ.erase a) (fun S => v (insert a S)) t - curve (univ.erase a) v t := by
    unfold curve
    rw [← sum_sub_distrib]
    simp only [← mul_sub]
    exact avg_diff (fun _ => t) v a
  have hb : b ∈ univ.erase a := mem_erase.mpr ⟨hab.symm, mem_univ b⟩
  have hb' := notMem_erase b (univ.erase a)
  rw [← insert_erase hb, curve_insert hb', curve_insert hb'] at h
  dsimp only
  rw [h]
  ring

-- U is the remainder after erasing both. f,g,k,l are the four sections
-- of v with first two bits 00,10,01,11 in that order.
theorem pair_curve {a b : α} (hab : a ≠ b) (v : Game α) (t : ℝ) :
    let U := (univ.erase a).erase b
    let f := v
    let g := fun S => v (insert a S)
    let k := fun S => v (insert b S)
    let l := fun S => v (insert a (insert b S))
    curve univ (diff a v) t =
      (1-t) * (curve U g t - curve U f t) + t * (curve U l t - curve U k t) ∧
    curve univ (diff b v) t =
      (1-t) * (curve U k t - curve U f t) + t * (curve U l t - curve U g t)
    := by
  refine ⟨first_curve hab v t, ?_⟩
  have h := first_curve hab.symm v t
  dsimp only at h ⊢
  have hl : (fun S => v (insert b (insert a S))) = (fun S => v (insert a (insert b S))) := by
    funext S
    rw [insert_comm]
  rw [erase_right_comm (a := b) (b := a), hl] at h
  exact h

theorem pair_influence {a b : α} (hab : a ≠ b) (v : Game α) :
    let U := (univ.erase a).erase b
    4 * (∑ i ∈ U, raw v i) = influence U v + influence U (fun S => v (insert a S))
      + influence U (fun S => v (insert b S)) + influence U (fun S => v (insert a (insert b S)))
    := by
  have hb : b ∈ univ.erase a := mem_erase.mpr ⟨hab.symm, mem_univ b⟩
  have hb' := notMem_erase b (univ.erase a)
  have total : influence univ v =
      raw v a + (raw v b + ∑ i ∈ (univ.erase a).erase b, raw v i) := by
    rw [add_sum_erase _ _ hb, add_sum_erase _ _ (mem_univ a)]
    rfl
  have h := split_influence (notMem_erase a univ) v
  rw [insert_erase (mem_univ a), ← insert_erase hb, curve_insert hb', curve_insert hb',
    split_influence hb', split_influence hb', total] at h
  have hp := pair_curve hab v (1/2)
  dsimp only at hp ⊢
  have ha : raw v a = _ := hp.1
  have hk : raw v b = _ := hp.2
  rw [ha, hk] at h
  linarith only [h]

end Inverse

#print axioms Inverse.pair_curve
#print axioms Inverse.pair_influence
