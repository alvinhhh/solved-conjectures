import HungSample

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace HungSample
open MeasureTheory Finset Set
open scoped Classical

theorem negative_density {Q h : ℝ → ℝ} (hc : Continuous Q) (hm : Measurable h)
    (hn : ∀ y, 0 ≤ h y) (hz : ∀ y ∉ Set.Ioo (0 : ℝ) 1, h y = 0)
    (hp : ∀ y ∈ Set.Ioo (0 : ℝ) 1, 0 < h y) (ha : StrictAntiOn h (Set.Ioo 0 1))
    (he : Measure.map Q unitLaw =
      (volume : Measure ℝ).withDensity (fun y => ENNReal.ofReal (h y))) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ y, 0 ≤ g y) ∧
      (∀ y ∉ Set.Ioo (-1 : ℝ) 0, g y = 0) ∧ (∀ y ∈ Set.Ioo (-1 : ℝ) 0, 0 < g y) ∧
      StrictMonoOn g (Set.Ioo (-1) 0) ∧
      Measure.map (fun t => -Q t) unitLaw =
        (volume : Measure ℝ).withDensity (fun y => ENNReal.ofReal (g y)) := by
  have hmem (y : ℝ) : -y ∈ Set.Ioo (0 : ℝ) 1 ↔ y ∈ Set.Ioo (-1 : ℝ) 0 := by
    rw [Set.mem_Ioo, Set.mem_Ioo, neg_pos, neg_lt]
    exact and_comm
  refine ⟨fun y => h (-y), hm.comp measurable_neg, fun y => hn (-y),
    fun y hy => hz (-y) (mt (hmem y).mp hy), fun y hy => hp (-y) ((hmem y).mpr hy), ?_, ?_⟩
  · intro x hx y hy hxy
    exact ha ((hmem y).mpr hy) ((hmem x).mpr hx) (neg_lt_neg hxy)
  · change Measure.map (Neg.neg ∘ Q) unitLaw = _
    rw [← Measure.map_map measurable_neg hc.measurable, he]
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (measurable_neg hs),
      withDensity_apply _ hs]
    have hnvol : Measure.map (Neg.neg : ℝ → ℝ) volume = volume := by
      simpa using Real.map_volume_mul_left (a := -1) (by norm_num)
    have hmap : Measure.map (Neg.neg : ℝ → ℝ) (volume.restrict (Neg.neg ⁻¹' s)) =
        volume.restrict s := by
      rw [← Measure.restrict_map measurable_neg hs, hnvol]
    rw [← hmap, measurableEmbedding_neg.lintegral_map]
    simp only [neg_neg]

end HungSample
