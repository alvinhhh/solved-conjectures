import ElephantGamma
import ElephantKernel
import ElephantProduct

open MeasureTheory ProbabilityTheory Real Elephant.Inversion Elephant.GammaLaw Elephant.Kernel
open scoped ENNReal
noncomputable section
namespace Elephant.Bridge

theorem combine {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {g : ℝ → ℝ} (hw : Weighted 0 g) (hn : ∀ t, 0 ≤ g t) (hz : lap g 0 = 1)
    {F : ℝ → ℝ} (hμ : ∀ s : ℝ, 0 ≤ s → Integrable (fun y => exp (-s*y)) μ ∧
      (∫ y, exp (-s*y) ∂μ) = F s) :
    ∃ Y : Measure ℝ, IsProbabilityMeasure Y ∧ ∀ s : ℝ, 0 ≤ s →
      Integrable (fun y => exp (-s*y)) Y ∧
      (∫ y, exp (-s*y) ∂Y) = F s * lap g s := by
  let w := fun x => ENNReal.ofReal (g x)
  have hm : Measurable w := hw.meas.ennreal_ofReal
  have ht : ∀ᵐ x ∂volume, w x < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  let ν := volume.withDensity w
  have hν : IsProbabilityMeasure ν := by
    constructor
    rw [lap_zero] at hz
    change volume.withDensity w Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    unfold w
    rw [← ofReal_integral_eq_lintegral_ofReal (hw.integrable le_rfl) (ae_of_all _ hn),
      hz, ENNReal.ofReal_one]
  let add := fun z : ℝ × ℝ => z.1 + z.2
  have hma : Measurable add := by unfold add; fun_prop
  refine ⟨(μ.prod ν).map add, (Measure.isProbabilityMeasure_map_iff
    hma.aemeasurable).mpr inferInstance, ?_⟩
  intro s hs
  have he : (fun y => (w y).toReal • exp (-s*y)) = tilt (-s) g := by
    ext y
    rw [show (w y).toReal = g y from ENNReal.toReal_ofReal (hn y), smul_eq_mul, mul_comm]
    rfl
  have hνi : Integrable (fun y => exp (-s*y)) ν := by
    rw [integrable_withDensity_iff_integrable_smul' hm ht, he]
    exact (hw.lower (neg_nonpos.mpr hs)).int
  have hνe : (∫ y, exp (-s*y) ∂ν) = lap g s := by
    rw [integral_withDensity_eq_integral_toReal_smul hm ht, he]
    rfl
  have hsum : (fun p => exp (-s * add p)) =
      (fun p : ℝ × ℝ => exp (-s*p.1) * exp (-s*p.2)) := by
    ext p
    rw [← exp_add, ← mul_add]
  obtain ⟨hi, hv⟩ := hμ s hs
  constructor
  · rw [integrable_map_measure (by fun_prop) hma.aemeasurable, Function.comp_def, hsum]
    exact hi.mul_prod hνi
  · rw [integral_map hma.aemeasurable (by fun_prop), hsum,
      integral_prod_mul (fun y : ℝ => exp (-s*y)) (fun y : ℝ => exp (-s*y)), hv, hνe]

theorem split_gamma {a l s : ℝ} (ha : 0 < a) (hl : 0 < l) (hs : 0 ≤ s) :
    ratio a s * ((s+2) / ((s+l)*(s+2/a))) / a^2 =
      Gamma (1+a*s) / Gamma (1+s/2) * ((s+1/a)/(s+l)) := by
  have h1 : 0 < 1 + a*s := by positivity
  have h2 : 0 < 2 + a*s := by positivity
  have h3 : 0 < 1 + s/2 := by positivity
  have hg := Gamma_pos_of_pos h3
  have hsl : 0 < s+l := by positivity
  have hsm : 0 < s+2/a := by positivity
  rw [ratio, show 3+a*s = 2+a*s+1 by ring, Gamma_add_one h2.ne',
    show Gamma (2+a*s) = (1+a*s) * Gamma (1+a*s) by
      rw [show 2+a*s = 1+a*s+1 by ring, Gamma_add_one h1.ne'],
    show 2+s/2 = 1+s/2+1 by ring, Gamma_add_one h3.ne']
  field_simp
  ring

theorem construct {a c d : ℝ} {h : ℝ → ℝ}
    (ha : 3/4 ≤ a) (ha' : a ≤ 1) (hc : 3/4 ≤ c) (hr : |1/a-1| ≤ 1/8)
    (hd : |d| < 1/16) (hh : Weighted (3/2) h) (hs : wnorm (3/2) h < 1/16)
    (hz : denom c (1/a) d h 0 = 1) :
    ∃ Y : Measure ℝ, IsProbabilityMeasure Y ∧ ∀ s : ℝ, 0 ≤ s →
      Integrable (fun y => exp (-s*y)) Y ∧
      (∫ y, exp (-s*y) ∂Y) =
        Gamma (1+a*s) / (Gamma (1+s/2) * denom c (1/a) d h s) := by
  obtain ⟨l, η, hl, hl', _, hη, hn, hdv⟩ := invert hc hr hd hh hs
  have ha0 : 0 < a := by linarith
  have hl0 : 0 < l := by linarith
  have hc0 : 0 < c := by linarith
  have hm : 2 ≤ 2/a := (le_div_iff₀ ha0).mpr (by linarith)
  have hm' : 2/a ≤ 8/3 := (div_le_iff₀ ha0).mpr (by linarith)
  obtain ⟨f, hf, hp, hshift, hfl⟩ := kernel_exists hl0 hl' hm hm'
  have he := hη.lower (by norm_num : (0:ℝ) ≤ 3/2)
  let b := 1 / (a^2 * c)
  let g := fun t => b * (f t + conv η f t)
  have hw : Weighted 0 g := (hf.add (he.conv hf)).scale b
  have hpos : ∀ t, 0 ≤ g t := fun t =>
    mul_nonneg (show 0 ≤ b by unfold b; positivity) (positive hl' hη (by linarith) hp hshift t)
  have heq (s : ℝ) (hs0 : 0 ≤ s) :
      ratio a s * lap g s = Gamma (1+a*s) / (Gamma (1+s/2) * denom c (1/a) d h s) := by
    have hs' := neg_nonpos.mpr hs0
    unfold g
    rw [lap_scale, hf.lap_add (he.conv hf) hs', he.lap_conv hf hs', hfl s hs0,
      show Gamma (1+a*s) / (Gamma (1+s/2) * denom c (1/a) d h s) =
        (Gamma (1+a*s) / Gamma (1+s/2)) * (1 / denom c (1/a) d h s) by
          rw [← div_div, ← div_eq_mul_one_div], (hdv s hs0).2,
      ← mul_assoc (Gamma (1+a*s) / Gamma (1+s/2)) _ (1+lap η s),
      ← mul_assoc (Gamma (1+a*s) / Gamma (1+s/2)) _ (1/c),
      ← split_gamma ha0 hl0 hs0]
    simp only [b, div_eq_mul_inv, mul_inv]
    ring
  have hzero := heq 0 le_rfl
  have hgz : lap g 0 = 1 := by
    rw [hz] at hzero
    norm_num [ratio] at hzero
    exact hzero
  obtain ⟨μ,hμ,ht⟩ := gamma_law ha ha'
  obtain ⟨Y,hY,hT⟩ := combine (μ := μ) hw hpos hgz (F := ratio a) ht
  exact ⟨Y, hY, fun s hs0 => ⟨(hT s hs0).1, (hT s hs0).2.trans (heq s hs0)⟩⟩


open ElephantMoment

/-- Interpolation alone suffices. No law giving the reciprocal transform is assumed. -/
theorem gaussian_of_interpolation {a ρ c d : ℝ} {h : ℝ → ℝ}
    {W : Measure ℝ} [IsProbabilityMeasure W]
    (ha : 3/4 ≤ a) (ha' : a ≤ 1) (hρ : 0 < ρ)
    (hc : 3/4 ≤ c) (hr : |1/a-1| ≤ 1/8)
    (hd : |d| < 1/16) (hh : Weighted (3/2) h) (hs : wnorm (3/2) h < 1/16)
    (hi : ∀ n : ℕ, denom c (1/a) d h ↑(2*n) =
      (Gamma (1 + a * ↑(2*n)) / ((2*n).factorial : ℝ) *
        (∫ w, w^(2*n) ∂W)) / ρ^(2*n)) :
    ∃ Y : Measure ℝ, IsProbabilityMeasure Y ∧ Inputs W Y a ρ (denom c (1/a) d h) ∧
      MemLp id 2 (xiLaw Y ρ) ∧ 0 < variance id (xiLaw Y ρ) ∧
      productLaw (xiLaw Y ρ) W = gaussianReal 0 1 := by
  have hz : denom c (1/a) d h 0 = 1 := by simpa using hi 0
  obtain ⟨Y, hY, hT⟩ := construct ha ha' hc hr hd hh hs hz
  have hI : Inputs W Y a ρ (denom c (1/a) d h) :=
    ⟨by linarith, hρ, hi, fun n => (hT ↑(2*n) (by positivity)).1,
      fun n => (hT ↑(2*n) (by positivity)).2⟩
  exact ⟨Y, hY, hI, hI.xi_variance.1, hI.xi_variance.2.2, hI.gaussian⟩
end Elephant.Bridge

open MeasureTheory ProbabilityTheory Real Elephant.Inversion ElephantMoment Filter
open scoped Topology
namespace Elephant.Bridge

/-- The smallness conditions hold on a left neighborhood of one. The actual
    walk law and interpolation are still mathematical inputs. -/
theorem near_one {W : ℝ → Measure ℝ} {ρ d : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hd : Tendsto d (𝓝[<] 1) (𝓝 0))
    (hn : Tendsto (fun a => wnorm (3/2) (h a)) (𝓝[<] 1) (𝓝 0))
    (hw : ∀ᶠ a in 𝓝[<] (1:ℝ), IsProbabilityMeasure (W a) ∧ 0 < ρ a ∧
      Weighted (3/2) (h a) ∧ ∀ n : ℕ, denom (2*a/(1+a)) (1/a) (d a) (h a) ↑(2*n) =
        (Gamma (1+a*↑(2*n)) / ((2*n).factorial : ℝ) *
          (∫ w, w^(2*n) ∂(W a))) / (ρ a)^(2*n)) :
    ∃ a₀ : ℝ, 3/4 < a₀ ∧ a₀ < 1 ∧ ∀ a : ℝ, a₀ < a → a < 1 →
      ∃ Y : Measure ℝ, IsProbabilityMeasure Y ∧
        Inputs (W a) Y a (ρ a) (denom (2*a/(1+a)) (1/a) (d a) (h a)) ∧
        MemLp id 2 (xiLaw Y (ρ a)) ∧ 0 < variance id (xiLaw Y (ρ a)) ∧
        productLaw (xiLaw Y (ρ a)) (W a) = gaussianReal 0 1 := by
  have hsmall := (hd.abs.eventually (gt_mem_nhds
    (show |(0:ℝ)| < 1/16 by norm_num))).and
    (hn.eventually (gt_mem_nhds (show (0:ℝ) < 1/16 by norm_num)))
  obtain ⟨b, hb, hbg⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hw.and hsmall)
  refine ⟨max b (8/9), lt_of_lt_of_le (by norm_num : (3:ℝ)/4 < 8/9) (le_max_right _ _),
    max_lt hb (by norm_num), ?_⟩
  intro a ha ha'
  obtain ⟨hba, hl⟩ := max_lt_iff.mp ha
  obtain ⟨⟨hP, hρ, hW, hi⟩, hd', hn'⟩ := hbg (show a ∈ Set.Ioo b 1 from ⟨hba,ha'⟩)
  have hp : 0 < a := by linarith
  have hc : 3/4 ≤ 2*a/(1+a) := (le_div_iff₀ (by positivity : 0 < 1+a)).mpr (by linarith)
  have hr : |1/a-1| ≤ 1/8 := by
    have low : 1 ≤ 1/a := (le_div_iff₀ hp).mpr (by linarith)
    have high : 1/a ≤ 9/8 := (div_le_iff₀ hp).mpr (by linarith)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact gaussian_of_interpolation (by linarith : 3/4 ≤ a) ha'.le hρ hc hr hd' hW hn' hi
end Elephant.Bridge
