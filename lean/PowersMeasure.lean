import PowersDensity
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace PowerLaw

open MeasureTheory Real Set Filter

/-- Extend the positive density by zero, retaining its pointwise values on the log scale. -/
theorem measure_of_simon (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hp : ∀ᵐ x ∂μ, 0 < x) (hs : SimonDensity μ) :
    ∃ f : ℝ → ℝ, (∀ x, 0 ≤ f x) ∧ (∀ x, x ≤ 0 → f x = 0) ∧
      AEMeasurable f volume ∧ μ = volume.withDensity (fun x => ENNReal.ofReal (f x)) ∧
      LC (fun t => f (exp t)) := by
  obtain ⟨g, hg, hmass, hlc⟩ := hs
  obtain ⟨u, -, hu, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have cover : Ioi (0 : ℝ) = ⋃ n, Ioi (u n) := by
    ext x
    simp only [mem_iUnion, mem_Ioi]
    exact ⟨fun hx => (ht.eventually (eventually_lt_nhds hx)).exists,
      fun ⟨n, hn⟩ => (hu n).trans hn⟩
  refine ⟨(Ioi 0).indicator g, fun x => indicator_nonneg (fun y _ => hg y) x,
    fun x hx => indicator_of_notMem (not_lt.mpr hx) g, ?_, ?_, ?_⟩
  · rw [aemeasurable_indicator_iff measurableSet_Ioi, cover, aemeasurable_iUnion_iff]
    intro n
    apply aemeasurable_Ioi_of_forall_Ioc
    intro b hb
    exact (hmass _ _ (hu n) hb).1.1.aemeasurable
  · have he : (fun x => ENNReal.ofReal ((Ioi 0).indicator g x)) =
        (Ioi 0).indicator (fun x => ENNReal.ofReal (g x)) := by
      funext x
      by_cases hx : x ∈ Ioi (0 : ℝ) <;> simp [hx]
    have hμ : μ.restrict (Ioi 0) = μ := Measure.restrict_eq_self_of_ae_mem hp
    rw [he, withDensity_indicator measurableSet_Ioi, ← restrict_withDensity measurableSet_Ioi,
      ← hμ, cover, Measure.restrict_iUnion_congr]
    intro n
    apply Measure.ext_of_Ioc
    intro a b _
    rw [Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
      Ioc_inter_Ioi]
    by_cases hab : a ⊔ u n < b
    · obtain ⟨hint, heq⟩ := hmass _ _ ((hu n).trans_le le_sup_right) hab
      rw [intervalIntegral.integral_of_le hab.le] at heq
      rw [withDensity_apply _ measurableSet_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal hint.1 (Eventually.of_forall hg),
        heq, ofReal_measureReal]
    · simp [Ioc_eq_empty hab]
  · simpa only [indicator_of_mem (mem_Ioi.mpr (exp_pos _))] using hlc

end PowerLaw
