import MixtureModel

set_option autoImplicit false
noncomputable section

namespace DisjointMixture

open MeasureTheory Set

variable {ν η : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
  {x y b : ℝ}

private theorem lower_integrable (h : ∀ᵐ u ∂ν, u ∈ Icc 0 b) :
    Integrable (fun u : ℝ => u) ν := by
  refine Integrable.of_bound measurable_id.aestronglyMeasurable b ?_
  filter_upwards [h] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg hu.1]
  exact hu.2

omit [IsProbabilityMeasure ν] in
private theorem lower_tail_null (h : ∀ᵐ u ∂ν, u ∈ Icc 0 b) :
    ν (Ioi b) = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [h] with u hu
  exact not_lt_of_ge hu.2

private theorem cdf_add_tail (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    ν.real (Iic x) + S ν x = 1 := by
  simpa only [compl_Iic, S] using
    (probReal_add_probReal_compl (μ := ν) (s := Iic x) measurableSet_Iic)

omit [IsProbabilityMeasure ν] in
theorem average_gt (h : Split ν η b) : b < average η := by
  have hle : (fun _ : ℝ => b) ≤ᵐ[η] (fun u => u) :=
    h.upper.mono fun _ hu => hu.le
  have havg : b ≤ average η := by
    simpa [average] using
      (integral_mono_ae (integrable_const b) h.finite hle)
  refine lt_of_le_of_ne havg ?_
  intro heq
  have heq' : (∫ _ : ℝ, b ∂η) = ∫ u : ℝ, u ∂η := by
    simpa [average] using heq
  have hae :=
    (integral_eq_iff_of_ae_le (integrable_const b) h.finite hle).mp heq'
  obtain ⟨u, hlt, he⟩ := (h.upper.and hae).exists
  exact (ne_of_lt hlt) he

theorem S_bounds (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    0 ≤ S ν x ∧ S ν x ≤ 1 := by
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

omit [IsProbabilityMeasure ν] in
theorem ST_end (h : ∀ᵐ u ∂ν, u ∈ Icc 0 b) : S ν b = 0 ∧ T ν b = 0 := by
  have hnull := lower_tail_null h
  constructor
  · simp [S, Measure.real, hnull]
  · simp [T, Measure.restrict_eq_zero.mpr hnull]

theorem T_bounds (h : ∀ᵐ u ∂ν, u ∈ Icc 0 b) (x : ℝ) :
    x * S ν x ≤ T ν x ∧ T ν x ≤ b * S ν x := by
  have hint := lower_integrable h
  constructor
  · calc
      x * S ν x = ∫ _ in Ioi x, x ∂ν := by
        simp only [S, setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ T ν x :=
        setIntegral_mono_on (integrable_const x) hint.integrableOn
          measurableSet_Ioi (fun _ hu => le_of_lt hu)
  · calc
      T ν x ≤ ∫ _ in Ioi x, b ∂ν :=
        setIntegral_mono_ae hint.integrableOn (integrable_const b)
          (h.mono fun _ hu => hu.2)
      _ = b * S ν x := by
        simp only [S, setIntegral_const, smul_eq_mul, mul_comm]

theorem S_diff (ν : Measure ℝ) [IsProbabilityMeasure ν] {x y : ℝ}
    (hxy : x ≤ y) : S ν x - S ν y = ν.real (Ioc x y) := by
  unfold S
  rw [← measureReal_sdiff (μ := ν) (Ioi_subset_Ioi hxy) measurableSet_Ioi,
    Ioi_sdiff_Ioi]

theorem T_diff (h : ∀ᵐ u ∂ν, u ∈ Icc 0 b) (hxy : x ≤ y) :
    x * ν.real (Ioc x y) ≤ T ν x - T ν y ∧
      T ν x - T ν y ≤ y * ν.real (Ioc x y) := by
  have hint := lower_integrable h
  have hdiff : T ν x - T ν y = ∫ u in Ioc x y, u ∂ν := by
    simpa only [T, Ioi_sdiff_Ioi] using
      (setIntegral_sdiff (μ := ν) (s := Ioi x) (t := Ioi y)
        measurableSet_Ioi hint.integrableOn (Ioi_subset_Ioi hxy)).symm
  rw [hdiff]
  constructor
  · calc
      x * ν.real (Ioc x y) = ∫ _ in Ioc x y, x ∂ν := by
        simp only [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ u in Ioc x y, u ∂ν :=
        setIntegral_mono_on (integrable_const x) hint.integrableOn
          measurableSet_Ioc (fun _ hu => hu.1.le)
  · calc
      (∫ u in Ioc x y, u ∂ν) ≤ ∫ _ in Ioc x y, y ∂ν :=
        setIntegral_mono_on hint.integrableOn (integrable_const y)
          measurableSet_Ioc (fun _ hu => hu.2)
      _ = y * ν.real (Ioc x y) := by
        simp only [setIntegral_const, smul_eq_mul, mul_comm]

theorem convex_chords (h : ∀ᵐ u ∂ν, u ∈ Icc 0 b)
    (hc : ConvexOn ℝ (Icc 0 b) (fun x => ν.real (Iic x))) : Chords ν b := by
  intro x y hx hxy hyb
  have hend := (ST_end h).1
  by_cases hyb_eq : y = b
  · rw [hyb_eq, sub_self, zero_mul, hend, mul_zero]
  · have hyb' : y < b := lt_of_le_of_ne hyb hyb_eq
    have hxb : x ≤ b := hxy.le.trans hyb
    have hxmem : x ∈ Icc 0 b := ⟨hx.le, hxb⟩
    have hbmem : b ∈ Icc 0 b := ⟨hx.le.trans hxb, le_rfl⟩
    have hcx := cdf_add_tail ν x
    have hcy := cdf_add_tail ν y
    have hcb := cdf_add_tail ν b
    have hmass : ν.real (Iic y) - ν.real (Iic x) = ν.real (Ioc x y) := by
      have hdiff := S_diff ν hxy.le
      linarith
    have hright : ν.real (Iic b) - ν.real (Iic y) = S ν y := by
      linarith
    have hslope := hc.slope_mono_adjacent hxmem hbmem hxy hyb'
    change (ν.real (Iic y) - ν.real (Iic x)) / (y - x) ≤
      (ν.real (Iic b) - ν.real (Iic y)) / (b - y) at hslope
    rw [hmass, hright] at hslope
    have hcross :=
      (div_le_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hyb')).mp hslope
    nlinarith only [hcross]

#print axioms average_gt
#print axioms S_bounds
#print axioms ST_end
#print axioms T_bounds
#print axioms S_diff
#print axioms T_diff
#print axioms convex_chords

end DisjointMixture
