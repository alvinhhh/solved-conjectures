import FosGame
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Joint measurability, uniform boundedness and left continuity in the quota. -/

namespace Fos
open Finset MeasureTheory SSI Filter
open scoped Topology

theorem weights_measurable (n : ℕ) (i : Fin n) :
    Measurable (fun y : Fin n → ℝ => weights y i) := by
  have h (j : Fin n) : Measurable (fun y : Fin n → ℝ => raw (y j)) := by
    have hj : Measurable (fun y : Fin n → ℝ => y j) := measurable_pi_apply j
    unfold raw
    exact (hj.const_mul eps).const_add 1
  unfold weights
  exact (h i).div (Finset.measurable_fun_sum univ fun j _ => h j)

private theorem winning_measurable {n : ℕ} (S : Finset (Fin n)) :
    Measurable (fun z : (Fin n → ℝ) × ℝ => V false (weights z.1) z.2 S) := by
  have h : Measurable (fun z : (Fin n → ℝ) × ℝ => W (weights z.1) S) := by
    unfold W
    apply Finset.measurable_fun_sum
    intro j _
    exact (weights_measurable n j).comp measurable_fst
  change Measurable (fun z : (Fin n → ℝ) × ℝ =>
    if z.2 ≤ W (weights z.1) S then (1 : ℝ) else 0)
  exact Measurable.ite (measurableSet_le measurable_snd h) measurable_const measurable_const

theorem pivot_measurable (n k : ℕ) :
    Measurable (fun z : (Fin n → ℝ) × ℝ => pivot k z.1 z.2) := by
  unfold pivot
  apply Finset.measurable_fun_sum
  intro i _
  refine Measurable.ite (measurable_fst (measurable_ranked n k i)) ?_ measurable_const
  unfold phi
  apply Finset.measurable_fun_sum
  intro S _
  exact measurable_const.mul ((winning_measurable (insert i S)).sub (winning_measurable S))

private theorem marginal_bound {n : ℕ} (w : Fin n → ℝ) (q : ℝ) (i : Fin n)
    (S : Finset (Fin n)) : |V false w q (insert i S) - V false w q S| ≤ 1 := by
  unfold V
  split <;> split <;> norm_num

theorem pivot_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (y : Fin n → ℝ) (q : ℝ), |pivot k y q| ≤ C := by
  let B (i : Fin n) := ∑ S ∈ (univ.erase i).powerset, |coeff (Fintype.card (Fin n)) S.card|
  have hB (i : Fin n) : 0 ≤ B i := sum_nonneg fun _ _ => abs_nonneg _
  have hsum : 0 ≤ ∑ i, B i := sum_nonneg fun i _ => hB i
  refine ⟨1 + ∑ i, B i, add_pos_of_pos_of_nonneg zero_lt_one hsum, ?_⟩
  intro k y q
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  unfold pivot
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  by_cases hi : ranked y k i
  · rw [ite_eq_left hi]
    unfold phi B
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (marginal_bound (weights y) q i S)
  · rw [ite_eq_right hi, abs_zero]
    exact hB i

private theorem winning_left {n : ℕ} (w : Fin n → ℝ) (S : Finset (Fin n)) (q : ℝ) :
    ContinuousWithinAt (fun t => V false w t S) (Set.Iio q) q := by
  change ContinuousWithinAt (fun t => if t ≤ W w S then (1 : ℝ) else 0) (Set.Iio q) q
  rcases le_or_gt q (W w S) with h | h
  · refine (continuousWithinAt_const (b := (1 : ℝ))).congr ?_ (ite_eq_left h)
    intro t ht
    exact ite_eq_left ((Set.mem_Iio.mp ht).le.trans h)
  · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ (ite_eq_right h.not_ge)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with t ht
    exact ite_eq_right (Set.mem_Ioi.mp ht).not_ge

private theorem pivot_left {n : ℕ} (k : ℕ) (y : Fin n → ℝ) (q : ℝ) :
    ContinuousWithinAt (fun t => pivot k y t) (Set.Iio q) q := by
  unfold ContinuousWithinAt pivot
  refine tendsto_finsetSum _ fun i _ => ?_
  by_cases hi : ranked y k i
  · simp only [ite_eq_left hi, phi]
    refine tendsto_finsetSum _ fun S _ => ?_
    exact tendsto_const_nhds.mul (((winning_left (weights y) (insert i S) q).tendsto).sub
      (winning_left (weights y) S q).tendsto)
  · simp only [ite_eq_right hi]
    exact tendsto_const_nhds

theorem power_left (n k : ℕ) (q : ℝ) :
    ContinuousWithinAt (power n k) (Set.Iio q) q := by
  obtain ⟨C, _, hC⟩ := pivot_bound n
  unfold ContinuousWithinAt power
  refine tendsto_integral_filter_of_dominated_convergence
    (μ := cube n) (F := fun t y => pivot k y t) (f := fun y => pivot k y q)
    (fun _ => C) ?_ ?_ (integrable_const C) ?_
  · refine Eventually.of_forall fun t => ?_
    have hp : Measurable (fun y : Fin n → ℝ => (y, t)) :=
      measurable_id.prodMk measurable_const
    have h := (pivot_measurable n k).comp hp
    simp only [Function.comp_def] at h
    exact h.aestronglyMeasurable
  · refine Eventually.of_forall fun t => Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs]
    exact hC k y t
  · exact Eventually.of_forall fun y => (pivot_left k y q).tendsto

end Fos

#print axioms Fos.weights_measurable
#print axioms Fos.pivot_measurable
#print axioms Fos.pivot_bound
#print axioms Fos.power_left
