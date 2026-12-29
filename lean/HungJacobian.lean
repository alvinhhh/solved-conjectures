import HungSample

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace HungSample
open MeasureTheory Finset Set
open scoped Classical

/-- A Jacobian calculation on the preimage of each measurable test set. -/
private theorem map_unitLaw_of_reciprocal {Q D h : ℝ → ℝ}
    (hc : Continuous Q) (hi : InjOn Q (Set.Ioo 0 1))
    (hd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Q (D x) x)
    (hp : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < D x)
    (him : Q '' Set.Ioo 0 1 = Set.Ioo (Q 0) (Q 1))
    (hz : ∀ y ∉ Set.Ioo (Q 0) (Q 1), h y = 0)
    (hr : ∀ x ∈ Set.Ioo (0 : ℝ) 1, h (Q x) = (D x)⁻¹) :
    Measure.map Q unitLaw = (volume : Measure ℝ).withDensity (fun y => ENNReal.ofReal (h y)) := by
  have hsup : Function.support (fun y => ENNReal.ofReal (h y)) ⊆ Set.Ioo (Q 0) (Q 1) := by
    intro y hy
    by_contra hout
    change ENNReal.ofReal (h y) ≠ 0 at hy
    exact hy (by rw [hz y hout, ENNReal.ofReal_zero])
  ext s hs
  have hm : MeasurableSet (Q ⁻¹' s ∩ Set.Ioo 0 1) := (hc.measurable hs).inter measurableSet_Ioo
  rw [Measure.map_apply hc.measurable hs, unitLaw, ← restrict_Ioo_eq_restrict_Ioc,
    Measure.restrict_apply (hc.measurable hs), withDensity_apply _ hs,
    ← setLIntegral_eq_of_support_subset (μ := volume.restrict s) hsup,
    Measure.restrict_restrict measurableSet_Ioo, Set.inter_comm (Set.Ioo (Q 0) (Q 1)),
    ← him, ← Set.image_preimage_inter,
    lintegral_image_eq_lintegral_abs_deriv_mul hm
      (fun x hx => (hd x hx.2).hasDerivWithinAt) (hi.mono Set.inter_subset_right),
    ← setLIntegral_one]
  refine setLIntegral_congr_fun hm ?_
  intro x hx
  change 1 = ENNReal.ofReal |D x| * ENNReal.ofReal (h (Q x))
  have hpos := hp x hx.2
  rw [abs_of_pos hpos, hr x hx.2, ← ENNReal.ofReal_mul hpos.le,
    mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one]

/-- The pushforward density is the reciprocal derivative on the open image.
The derivative may vanish at either endpoint. -/
theorem quantile_density {Q D : ℝ → ℝ}
    (hs : StrictMonoOn Q (Set.Icc 0 1)) (hc : Continuous Q)
    (hd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Q (D x) x)
    (hp : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < D x) (hcD : Continuous D) :
    ∃ h : ℝ → ℝ, Measurable h ∧ (∀ y, 0 ≤ h y) ∧
      (∀ y ∉ Set.Ioo (Q 0) (Q 1), h y = 0) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, h (Q x) = (D x)⁻¹) ∧
      Measure.map Q unitLaw = (volume : Measure ℝ).withDensity (fun y => ENNReal.ofReal (h y)) := by
  have him := hc.continuousOn.image_Ioo_of_strictMonoOn zero_le_one hs
  have hi : InjOn Q (Set.Ioo 0 1) := hs.injOn.mono Ioo_subset_Icc_self
  have he := hc.continuousOn.measurableEmbedding measurableSet_Ioo hi
  obtain ⟨g, hg, hgQ⟩ := he.exists_measurable_extend
    (g := fun x => (x : ℝ)) measurable_subtype_coe (fun _ => ⟨0⟩)
  let h := (Set.Ioo (Q 0) (Q 1)).indicator (fun y => (D (g y))⁻¹)
  have hz : ∀ y ∉ Set.Ioo (Q 0) (Q 1), h y = 0 := fun _ hy => Set.indicator_of_notMem hy _
  have hr : ∀ x ∈ Set.Ioo (0 : ℝ) 1, h (Q x) = (D x)⁻¹ := by
    intro x hx
    have hmem : Q x ∈ Set.Ioo (Q 0) (Q 1) := hs.image_Ioo_subset (mem_image_of_mem Q hx)
    have hleft : g (Q x) = x := congrFun hgQ ⟨x, hx⟩
    unfold h
    rw [Set.indicator_of_mem hmem, hleft]
  refine ⟨h, (hcD.measurable.comp hg).inv.indicator measurableSet_Ioo, ?_, hz, hr,
    map_unitLaw_of_reciprocal hc hi hd hp him hz hr⟩
  intro y
  by_cases hy : y ∈ Set.Ioo (Q 0) (Q 1)
  · rw [← him] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hr x hx]
    exact (inv_pos.mpr (hp x hx)).le
  · exact (hz y hy).ge

end HungSample
