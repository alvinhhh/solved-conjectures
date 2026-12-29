import HungSample

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace HungSample
open MeasureTheory Finset Set
open scoped Classical

private theorem box_preimage_meas {k n : ℕ} (s : Finset (Fin k)) (e : Fin k → Fin n)
    (u t : (Fin n → ℝ) → ℝ) (hu : Measurable u) (ht : Measurable t) :
    MeasurableSet {x : Fin n → ℝ | (fun a => x (e a)) ∈ box s (u x) (t x)} := by
  change MeasurableSet {x : Fin n → ℝ | ∀ a, if a ∈ s then x (e a) < u x else t x < x (e a)}
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun a => ?_
  by_cases ha : a ∈ s
  · simp only [ite_eq_left ha]
    exact measurableSet_lt (measurable_pi_apply (e a)) hu
  · simp only [ite_eq_right ha]
    exact measurableSet_lt ht (measurable_pi_apply (e a))

theorem oneCell_meas {k : ℕ} (s : Finset (Fin k)) (j : Fin (k+1)) :
    MeasurableSet (oneCell s j) :=
  box_preimage_meas s j.succAbove (fun x => x j) (fun x => x j)
    (measurable_pi_apply j) (measurable_pi_apply j)

theorem pairCell_meas {k : ℕ} (s : Finset (Fin k)) (j : Fin (k+2)) (l : Fin (k+1)) :
    MeasurableSet (pairCell s j l) := by
  rw [pairCell, Set.ofPred_and]
  apply MeasurableSet.inter
  · exact measurableSet_lt (measurable_pi_apply (j.succAbove l)) (measurable_pi_apply j)
  · exact box_preimage_meas s (fun a => j.succAbove (l.succAbove a))
      (fun x => x (j.succAbove l)) (fun x => x j)
      (measurable_pi_apply (j.succAbove l)) (measurable_pi_apply j)

theorem lowerCell_meas {k : ℕ} (s : Finset (Fin k)) (l : Fin (k+1)) (t : ℝ) :
    MeasurableSet {x : Fin (k+1) → ℝ | x l < t ∧
      (fun a => x (l.succAbove a)) ∈ box s (x l) t} := by
  rw [Set.ofPred_and]
  apply MeasurableSet.inter
  · exact measurableSet_lt (measurable_pi_apply l) measurable_const
  · exact box_preimage_meas s l.succAbove (fun x => x l) (fun _ => t)
      (measurable_pi_apply l) measurable_const

theorem cube_cont_integrable {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) :
    Integrable f (sample unitLaw n) := by
  let C := Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1)
  have hc : IsCompact C := isCompact_univ_pi fun _ => isCompact_Icc
  have hm : C ∈ ae (sample unitLaw n) := by
    have hunit : unitLaw (Set.Icc 0 1) = 1 := by
      rw [unitLaw, Measure.restrict_apply measurableSet_Icc,
        Set.inter_eq_self_of_subset_right Set.Ioc_subset_Icc_self]
      simp
    rw [mem_ae_iff_prob_eq_one hc.measurableSet]
    unfold C sample
    rw [Measure.pi_pi]
    simp [hunit]
  have hi : IntegrableOn f C (sample unitLaw n) := hf.continuousOn.integrableOn_compact hc
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (s := C) hm] at hi
  exact hi

end HungSample
