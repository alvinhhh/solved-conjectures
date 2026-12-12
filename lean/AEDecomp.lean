import IVSlices
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Finset.Lattice.Lemmas

namespace AERound
open SSI Inverse Finset

variable {α : Type} [DecidableEq α]

theorem split_curve {K R : Finset α} (h : Disjoint K R) (v : Game α) (t : ℝ) :
    curve (K ∪ R) v t =
      ∑ A ∈ K.powerset, mass K (fun _ => t) A * curve R (fun B => v (A ∪ B)) t := by
  induction K using Finset.induction_on generalizing v with
  | empty => simp [mass]
  | @insert i K hi ih =>
    obtain ⟨hiR, hKR⟩ := disjoint_insert_left.mp h
    have hiKR : i ∉ K ∪ R := by simp [hi, hiR]
    rw [insert_union, curve_insert hiKR, ih hKR v, ih hKR (fun S => v (insert i S)),
      mass_pair _ hi, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun A _ => ?_
    simp only [insert_union]
    ring

private theorem curve_diff_insert {i : α} {R : Finset α} (hi : i ∉ R) (v : Game α) (t : ℝ) :
    curve (insert i R) (diff i v) t =
      curve R (fun S => v (insert i S)) t - curve R v t := by
  unfold curve
  rw [mass_pair _ hi, ← sum_sub_distrib]
  refine sum_congr rfl fun S hS => ?_
  have hiS : i ∉ S := fun h => hi (mem_powerset.mp hS h)
  simp only [diff, erase_eq_of_notMem hiS, erase_insert hiS, insert_idem]
  ring

theorem curve_deriv (R : Finset α) (v : Game α) (t : ℝ) :
    HasDerivAt (curve R v) (∑ i ∈ R, curve R (diff i v) t) t := by
  induction R using Finset.induction_on generalizing v with
  | empty =>
    have hzero : curve ∅ v = fun _ => v ∅ := by
      funext x
      simp [curve, mass]
    rw [hzero, sum_empty]
    exact hasDerivAt_const t (v ∅)
  | @insert i R hi ih =>
    let w : Game α := fun S => v (insert i S)
    have hrest : (∑ j ∈ R, curve (insert i R) (diff j v) t) =
        (1-t) * (∑ j ∈ R, curve R (diff j v) t) + t * (∑ j ∈ R, curve R (diff j w) t) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
      have hdiff : (fun S => diff j v (insert i S)) = diff j w := by
        funext S
        simp only [w, diff, erase_insert_of_ne hij, insert_comm j i]
      rw [curve_insert hi, hdiff]
    have ht := hasDerivAt_id' t
    have hd := ((ht.const_sub 1).mul (ih v)).add (ht.mul (ih w))
    rw [show curve (insert i R) v = (fun x => (1-x) * curve R v x + x * curve R w x)
          from funext (curve_insert hi v),
        sum_insert hi, curve_diff_insert hi, hrest]
    convert hd using 1
    dsimp [w]
    ring

theorem curve_cont (R : Finset α) (v : Game α) : Continuous (curve R v) :=
  continuous_iff_continuousAt.mpr fun t => (curve_deriv R v t).continuousAt

end AERound

#print axioms AERound.split_curve
#print axioms AERound.curve_deriv
#print axioms AERound.curve_cont
