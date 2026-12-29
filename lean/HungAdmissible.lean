import HungMoments
import HungDistinct

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace HungSample
open MeasureTheory ProbabilityTheory Set

/-- Every adjacent Pearson correlation in the product sample is well defined. -/
def Admissible (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧
  (∀ n : ℕ, iIndepFun (fun j : Fin n => fun x : Fin n → ℝ => x j) (sample μ n) ∧
    ∀ j : Fin n, HasLaw (fun x : Fin n → ℝ => x j) μ (sample μ n)) ∧
  (∀ n i : ℕ, 1 ≤ i → i ≤ n →
    Integrable (fun x => rankVal x i) (sample μ n) ∧
    Integrable (fun x => rankVal x i ^ 2) (sample μ n) ∧
    0 < (∫ x, rankVal x i ^ 2 ∂sample μ n) - (∫ x, rankVal x i ∂sample μ n) ^ 2) ∧
  ∀ n i : ℕ, 1 ≤ i → i < n →
    Integrable (fun x => rankVal x i * rankVal x (i+1)) (sample μ n)

/-- The density is positive on the indicated open interval and zero elsewhere. -/
def Law (μ : Measure ℝ) (h : ℝ → ℝ) (a b : ℝ) : Prop :=
  Admissible μ ∧ Measurable h ∧ (∀ y, 0 ≤ h y) ∧
    (∀ y ∉ Ioo a b, h y = 0) ∧ (∀ y ∈ Ioo a b, 0 < h y) ∧
    μ = (volume : Measure ℝ).withDensity (fun y => ENNReal.ofReal (h y))

theorem admissible {Q h : ℝ → ℝ} (hc : Continuous Q)
    (he : Measure.map Q unitLaw =
      (volume : Measure ℝ).withDensity (fun y => ENNReal.ofReal (h y))) :
    Admissible (Measure.map Q unitLaw) := by
  let μ := Measure.map Q unitLaw
  have prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).mpr unitProb
  have atom : NullSingletonClass μ := by
    change NullSingletonClass (Measure.map Q unitLaw)
    rw [he]
    infer_instance
  have hcl : IsCompact (Q '' Icc 0 1) := isCompact_Icc.image hc
  obtain ⟨a,ha⟩ := hcl.bddBelow
  obtain ⟨b,hb⟩ := hcl.bddAbove
  have hs : ∀ᵐ y ∂μ, y ∈ Icc a b := by
    refine (ae_map_iff hc.measurable.aemeasurable measurableSet_Icc).mpr ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_
    have hu' : Q u ∈ Q '' Icc 0 1 := ⟨u, Ioc_subset_Icc_self hu, rfl⟩
    exact ⟨ha hu',hb hu'⟩
  refine ⟨prob, atom, fun n => ⟨?_, ?_⟩, fun _ _ hi hn => ?_, fun _ _ hi hn => ?_⟩
  · exact iIndepFun_pi (μ := fun _ : Fin n => μ) (X := fun _ => id) (fun _ => aemeasurable_id)
  · exact fun j => (measurePreserving_eval (fun _ : Fin n => μ) j).hasLaw
  · exact ⟨rank_integrable hs hi hn, rank_sq_integrable hs hi hn, rank_variance_pos hs hi hn⟩
  · exact rank_adjacent_integrable hs hi hn

end HungSample
