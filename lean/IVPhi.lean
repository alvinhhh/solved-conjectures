import IVDefs
import SSIPath
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Inverse
open Finset SSI Polynomial

private theorem primitive_exists (P : ℝ[X]) : ∃ Q : ℝ[X], derivative Q = P := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨F, rfl⟩ := hp
    obtain ⟨G, rfl⟩ := hq
    exact ⟨F + G, map_add derivative F G⟩
  | monomial n c =>
    refine ⟨monomial (n+1) (c / (n+1 : ℝ)), ?_⟩
    rw [derivative_monomial_succ, div_mul_cancel₀ _ (by positivity : (n+1 : ℝ) ≠ 0)]

private theorem area_integral (P : ℝ[X]) :
    area 0 1 P = ∫ t in (0:ℝ)..1, P.eval t := by
  obtain ⟨Q, rfl⟩ := primitive_exists P
  have hc : Continuous (fun x => (derivative Q).eval x) :=
    continuous_iff_continuousAt.mpr fun x => ((derivative Q).hasDerivAt x).continuousAt
  rw [area_deriv, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => Q.hasDerivAt x) (hc.intervalIntegrable 0 1)]

variable {α : Type} [DecidableEq α] [Fintype α]

/-- Integrating the pivotal probability along the diagonal gives the Shapley value. -/
theorem phi_integral (v : Game α) (i : α) :
    phi v i = ∫ t in (0:ℝ)..1, curve univ (diff i v) t := by
  rw [← area_phi, area_integral]
  simp only [eval_path, Pi.zero_apply, add_zero, avg, curve]

theorem phi_sum {v : Game α} (h : Simple v) : ∑ i, phi v i = 1 := by
  have he := area_deriv 0 1 (path 0 v)
  rw [deriv_path, D, path_sum, map_sum, eval_path, eval_path] at he
  simpa only [area_phi, Pi.zero_apply, add_zero, avg_univ, avg_zero, h.2.2.2,
    h.2.2.1, sub_zero] using he

/-- Some voter must have a positive swing since otherwise every predecessor
term of every Shapley value vanishes. -/
private theorem positive_swing {v : Game α} (h : Simple v) :
    ∃ i : α, ∃ S ∈ (univ.erase i).powerset, v S < v (insert i S) := by
  by_contra hnone
  have hz : (∑ i, phi v i) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    unfold phi
    refine sum_eq_zero fun S hS => ?_
    have he : v (insert i S) = v S := le_antisymm
      (not_lt.mp fun hlt => hnone ⟨i, S, hS, hlt⟩) (h.1 (subset_insert i S))
    rw [he, sub_self, mul_zero]
  rw [phi_sum h] at hz
  exact one_ne_zero hz

theorem raw_sum_pos {v : Game α} (h : Simple v) : 0 < ∑ i, raw v i := by
  have hm (i : α) (S : Finset α) :
      0 < mass (univ.erase i) (fun _ => (1/2:ℝ)) S := by
    unfold mass
    refine prod_pos fun j _ => ?_
    split <;> norm_num
  have hn (i : α) (S : Finset α) :
      0 ≤ mass (univ.erase i) (fun _ => (1/2:ℝ)) S * (v (insert i S) - v S) :=
    mul_nonneg (hm i S).le (sub_nonneg.mpr (h.1 (subset_insert i S)))
  have he (i : α) : raw v i = ∑ S ∈ (univ.erase i).powerset,
      mass (univ.erase i) (fun _ => (1/2:ℝ)) S * (v (insert i S) - v S) :=
    avg_diff (fun _ => (1/2:ℝ)) v i
  obtain ⟨i, S, hS, hs⟩ := positive_swing h
  simp only [he]
  exact sum_pos' (fun j _ => sum_nonneg fun T _ => hn j T)
    ⟨i, mem_univ i, sum_pos' (fun T _ => hn i T) ⟨S, hS, mul_pos (hm i S) (sub_pos.mpr hs)⟩⟩

end Inverse

#print axioms Inverse.phi_integral
#print axioms Inverse.phi_sum
#print axioms Inverse.raw_sum_pos
