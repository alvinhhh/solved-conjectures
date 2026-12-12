import MixtureModel

set_option autoImplicit false
noncomputable section

namespace DisjointMixture
open Set MeasureTheory

private theorem mix_den_pos {t : ℝ} (ht : 0 < t) : 0 < 1 + t := by
  linarith

theorem mix_prob (ν η : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    {t : ℝ} (ht : 0 < t) : IsProbabilityMeasure (mixture ν η t) := by
  have hd := mix_den_pos ht
  have hp : 0 ≤ t / (1 + t) := div_nonneg ht.le hd.le
  have hq : 0 ≤ 1 / (1 + t) := div_nonneg zero_le_one hd.le
  constructor
  change (ENNReal.ofReal (t / (1 + t)) • ν +
    ENNReal.ofReal (1 / (1 + t)) • η) univ = 1
  simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp hq]
  have hw : t / (1 + t) + 1 / (1 + t) = 1 := by
    field_simp [hd.ne']
    ring
  rw [hw]
  simp

private theorem mix_lower_integrable {ν η : Measure ℝ} [IsProbabilityMeasure ν]
    {b : ℝ} (h : Split ν η b) : Integrable (fun u : ℝ => u) ν := by
  apply (integrable_const b : Integrable (fun _ : ℝ => b) ν).mono'
    measurable_id.aestronglyMeasurable
  filter_upwards [h.lower] with u hu
  simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg hu.1] using hu.2

theorem mix_integrable {ν η : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    {b t : ℝ} (h : Split ν η b) (_ht : 0 < t) :
    Integrable (fun u : ℝ => u) (mixture ν η t) := by
  exact ((mix_lower_integrable h).smul_measure ENNReal.ofReal_ne_top).add_measure
    (h.finite.smul_measure ENNReal.ofReal_ne_top)

private theorem mix_S_nonneg (ν : Measure ℝ) (x : ℝ) : 0 ≤ S ν x :=
  ENNReal.toReal_nonneg

private theorem mix_S {ν η : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    S (mixture ν η t) x = t / (1 + t) * S ν x + 1 / (1 + t) * S η x := by
  have hd := mix_den_pos ht
  have hp : 0 ≤ t / (1 + t) := div_nonneg ht.le hd.le
  have hq : 0 ≤ 1 / (1 + t) := div_nonneg zero_le_one hd.le
  have hfin (α : ℝ) (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
      (ENNReal.ofReal α • ρ) (Ioi x) ≠ ⊤ := by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  unfold S mixture
  rw [measureReal_add_apply (hfin _ ν) (hfin _ η),
    measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq]

private theorem mix_T {ν η : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    {b t : ℝ} (h : Split ν η b) (ht : 0 < t) (x : ℝ) :
    T (mixture ν η t) x = t / (1 + t) * T ν x + 1 / (1 + t) * T η x := by
  have hd := mix_den_pos ht
  have hp : 0 ≤ t / (1 + t) := div_nonneg ht.le hd.le
  have hq : 0 ≤ 1 / (1 + t) := div_nonneg zero_le_one hd.le
  unfold T mixture
  simp only [Measure.restrict_add, Measure.restrict_smul]
  rw [integral_add_measure
    ((mix_lower_integrable h).restrict.smul_measure ENNReal.ofReal_ne_top)
    (h.finite.restrict.smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure, ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq,
    smul_eq_mul]

private theorem mix_residual_formula {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hi : Integrable (fun u : ℝ => u) ρ) {x : ℝ} (hx : x ≠ 0)
    (hs : S ρ x ≠ 0) : residual ρ x + 1 = T ρ x / (x * S ρ x) := by
  unfold residual
  rw [integral_sub hi.restrict (integrable_const x), setIntegral_const]
  change ((T ρ x - S ρ x * x) / S ρ x) / x + 1 = T ρ x / (x * S ρ x)
  field_simp [hx, hs]
  ring

private theorem mix_upper_restrict {ν η : Measure ℝ} {b x : ℝ}
    (h : Split ν η b) (hx : x ≤ b) : η.restrict (Ioi x) = η := by
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [h.upper] with u hu
  exact lt_of_le_of_lt hx hu

private theorem mix_upper_S {ν η : Measure ℝ} [IsProbabilityMeasure η] {b x : ℝ}
    (h : Split ν η b) (hx : x ≤ b) : S η x = 1 := by
  have hr := congrArg (fun ρ : Measure ℝ => ρ univ) (mix_upper_restrict h hx)
  have hm : η (Ioi x) = 1 := by simpa using hr
  simp [S, Measure.real, hm]

private theorem mix_upper_T {ν η : Measure ℝ} {b x : ℝ}
    (h : Split ν η b) (hx : x ≤ b) : T η x = average η := by
  simp only [T, mix_upper_restrict h hx, average]

private theorem mix_lower_restrict {ν η : Measure ℝ} {b x : ℝ}
    (h : Split ν η b) (hx : b ≤ x) : ν.restrict (Ioi x) = 0 := by
  apply Measure.restrict_eq_zero.mpr
  have hn : ∀ᵐ u ∂ν, u ∉ Ioi x := by
    filter_upwards [h.lower] with u hu
    exact not_lt.mpr (hu.2.trans hx)
  change ν {u : ℝ | x < u} = 0
  simpa using ae_iff.mp hn

private theorem mix_lower_S {ν η : Measure ℝ} {b x : ℝ}
    (h : Split ν η b) (hx : b ≤ x) : S ν x = 0 := by
  have hr := congrArg (fun ρ : Measure ℝ => ρ univ) (mix_lower_restrict h hx)
  have hm : ν (Ioi x) = 0 := by simpa using hr
  simp [S, Measure.real, hm]

private theorem mix_lower_T {ν η : Measure ℝ} {b x : ℝ}
    (h : Split ν η b) (hx : b ≤ x) : T ν x = 0 := by
  simp only [T, mix_lower_restrict h hx, integral_zero_measure]

private theorem mix_low_survival {ν η : Measure ℝ} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure η] {b t x : ℝ} (h : Split ν η b) (ht : 0 < t)
    (hx : x ≤ b) : 0 < S (mixture ν η t) x := by
  rw [mix_S ht x, mix_upper_S h hx]
  have hp : 0 ≤ t / (1 + t) * S ν x :=
    mul_nonneg (div_nonneg ht.le (mix_den_pos ht).le) (mix_S_nonneg ν x)
  have hq : 0 < 1 / (1 + t) := div_pos zero_lt_one (mix_den_pos ht)
  nlinarith

private theorem mix_low_formula {ν η : Measure ℝ} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure η] {b t x : ℝ} (h : Split ν η b) (ht : 0 < t)
    (hx : 0 < x) (hxb : x ≤ b) :
    residual (mixture ν η t) x + 1 = score ν (average η) t x := by
  let _ := mix_prob ν η ht
  have hd := mix_den_pos ht
  have hq : 0 < 1 + t * S ν x := by
    have hs := mul_nonneg ht.le (mix_S_nonneg ν x)
    linarith
  have hS : S (mixture ν η t) x = (1 + t * S ν x) / (1 + t) := by
    rw [mix_S ht x, mix_upper_S h hxb]
    ring
  have hT : T (mixture ν η t) x = (average η + t * T ν x) / (1 + t) := by
    rw [mix_T h ht x, mix_upper_T h hxb]
    ring
  rw [mix_residual_formula (mix_integrable h ht) hx.ne'
    (mix_low_survival h ht hxb).ne', hS, hT]
  unfold score scale
  field_simp [hd.ne', hx.ne', hq.ne']

private theorem mix_upper_survival {ν η : Measure ℝ} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure η] {b t x : ℝ} (h : Split ν η b) (ht : 0 < t)
    (hbx : b ≤ x) : 0 < S (mixture ν η t) x ↔ 0 < S η x := by
  rw [mix_S ht x, mix_lower_S h hbx]
  simp only [mul_zero, zero_add]
  have hc : 0 < 1 / (1 + t) := div_pos zero_lt_one (mix_den_pos ht)
  constructor
  · intro hm
    by_contra hh
    have hs : S η x ≤ 0 := le_of_not_gt hh
    have hp := mul_nonpos_of_nonneg_of_nonpos hc.le hs
    linarith
  · exact fun hs => mul_pos hc hs

private theorem mix_upper_residual {ν η : Measure ℝ} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure η] {b t x : ℝ} (h : Split ν η b) (ht : 0 < t)
    (hx : 0 < x) (hbx : b ≤ x) (hs : 0 < S η x) :
    residual (mixture ν η t) x = residual η x := by
  let _ := mix_prob ν η ht
  have hd := mix_den_pos ht
  have hsm := (mix_upper_survival h ht hbx).mpr hs
  have hS : S (mixture ν η t) x = 1 / (1 + t) * S η x := by
    rw [mix_S ht x, mix_lower_S h hbx]
    ring
  have hT : T (mixture ν η t) x = 1 / (1 + t) * T η x := by
    rw [mix_T h ht x, mix_lower_T h hbx]
    ring
  have hr : residual (mixture ν η t) x + 1 = residual η x + 1 := by
    rw [mix_residual_formula (mix_integrable h ht) hx.ne' hsm.ne',
      mix_residual_formula h.finite hx.ne' hs.ne', hS, hT]
    field_simp [hd.ne', hx.ne', hs.ne']
  linarith

theorem transfer {ν η : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    {b t : ℝ} (h : Split ν η b) (ht : 0 < t) :
    DGMRL (mixture ν η t) ↔ Preserves ν b (average η) t := by
  constructor
  · intro hg x hx y hy hxy
    have hxm : x ∈ ages (mixture ν η t) := ⟨hx.1, mix_low_survival h ht hx.2⟩
    have hym : y ∈ ages (mixture ν η t) := ⟨hy.1, mix_low_survival h ht hy.2⟩
    have hr := hg hxm hym hxy
    have hfx := mix_low_formula h ht hx.1 hx.2
    have hfy := mix_low_formula h ht hy.1 hy.2
    linarith
  · intro hp x hx y hy hxy
    rcases le_total y b with hyb | hby
    · have hxb := hxy.trans hyb
      have hs := hp ⟨hx.1, hxb⟩ ⟨hy.1, hyb⟩ hxy
      have hfx := mix_low_formula h ht hx.1 hxb
      have hfy := mix_low_formula h ht hy.1 hyb
      linarith
    · have hsy := (mix_upper_survival h ht hby).mp hy.2
      by_cases hxb : x ≤ b
      · have hsb : 0 < S η b := by rw [mix_upper_S h le_rfl]; exact zero_lt_one
        have hs := hp ⟨hx.1, hxb⟩ ⟨h.pos, le_rfl⟩ hxb
        have hfx := mix_low_formula h ht hx.1 hxb
        have hfb := mix_low_formula h ht h.pos le_rfl
        have hlow : residual (mixture ν η t) b ≤ residual (mixture ν η t) x := by
          linarith
        calc
          residual (mixture ν η t) y = residual η y :=
            mix_upper_residual h ht hy.1 hby hsy
          _ ≤ residual η b := h.decreasing ⟨h.pos, hsb⟩ ⟨hy.1, hsy⟩ hby
          _ = residual (mixture ν η t) b :=
            (mix_upper_residual h ht h.pos le_rfl hsb).symm
          _ ≤ residual (mixture ν η t) x := hlow
      · have hbx : b ≤ x := (lt_of_not_ge hxb).le
        have hsx := (mix_upper_survival h ht hbx).mp hx.2
        rw [mix_upper_residual h ht hy.1 hby hsy,
          mix_upper_residual h ht hx.1 hbx hsx]
        exact h.decreasing ⟨hx.1, hsx⟩ ⟨hy.1, hsy⟩ hxy

#print axioms mix_prob
#print axioms mix_integrable
#print axioms transfer

end DisjointMixture
