import AEDefs
import AEDecomp
import IVPhi

namespace AERound
open Finset SSI Inverse

variable {α : Type} [DecidableEq α] [Fintype α]

/-- A tail voter's marginal contribution commutes with fixing the head. -/
private theorem tail_curve_sum (K : Finset α) (v : Game α) (t : ℝ) :
    ∑ i ∈ Kᶜ, curve univ (diff i v) t =
      ∑ A ∈ K.powerset, mass K (fun _ => t) A * deriv (slice K v A) t := by
  have hs (i : α) : curve univ (diff i v) t =
      ∑ A ∈ K.powerset, mass K (fun _ => t) A *
        curve Kᶜ (fun B => diff i v (A ∪ B)) t := by
    rw [← union_compl K]
    exact split_curve disjoint_compl_right (diff i v) t
  simp only [hs]
  rw [sum_comm]
  refine sum_congr rfl fun A hA => ?_
  have hd : deriv (slice K v A) t =
      ∑ i ∈ Kᶜ, curve Kᶜ (diff i (fun B => v (A ∪ B))) t :=
    (curve_deriv Kᶜ (fun B => v (A ∪ B)) t).deriv
  rw [hd, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hiA : i ∉ A := fun h => mem_compl.mp hi (mem_powerset.mp hA h)
  have he : (fun B => diff i v (A ∪ B)) = diff i (fun B => v (A ∪ B)) := by
    funext B
    simp only [diff, union_insert, erase_union_distrib, erase_eq_of_notMem hiA]
  rw [he]

private theorem weighted_slice_cont (K : Finset α) (v : Game α) (A : Finset α) :
    Continuous (fun t : ℝ => mass K (fun _ => t) A * deriv (slice K v A) t) := by
  have hm : Continuous (fun t : ℝ => mass K (fun _ => t) A) := by
    unfold mass
    refine continuous_finsetProd (f := fun i (t : ℝ) => if i ∈ A then t else 1 - t)
      K fun i _ => ?_
    by_cases hi : i ∈ A
    · simp only [ite_eq_left hi]
      exact continuous_id
    · simp only [ite_eq_right hi]
      exact continuous_const.sub continuous_id
  have hd : Continuous (deriv (slice K v A)) := by
    rw [show deriv (slice K v A) =
      (fun t => ∑ i ∈ Kᶜ, curve Kᶜ (diff i (fun B => v (A ∪ B))) t)
      from funext fun t => (curve_deriv Kᶜ (fun B => v (A ∪ B)) t).deriv]
    exact continuous_finsetSum _ fun i _ => curve_cont _ _
  exact hm.mul hd

/-- Total Shapley–Shubik power outside K, by conditioning on the head coalition. -/
theorem tail_eq (K : Finset α) (v : Game α) :
    tail K v = ∑ A ∈ K.powerset, ∫ t in (0:ℝ)..1,
      mass K (fun _ => t) A * deriv (slice K v A) t := by
  simp only [tail, phi_integral]
  rw [← intervalIntegral.integral_finsetSum
        (f := fun i => curve univ (diff i v))
        (fun i _ => (curve_cont univ (diff i v)).intervalIntegrable 0 1),
      ← intervalIntegral.integral_finsetSum
        (f := fun A t => mass K (fun _ => t) A * deriv (slice K v A) t)
        (fun A _ => (weighted_slice_cont K v A).intervalIntegrable 0 1)]
  exact intervalIntegral.integral_congr fun t _ => tail_curve_sum K v t

end AERound

#print axioms AERound.tail_eq
