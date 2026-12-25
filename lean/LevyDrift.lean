import LevyIntegral

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace LevyWeights

open Set Filter Real
open scoped Topology

open MeasureTheory Finset intervalIntegral

variable {ι : Type*} [Fintype ι] {a b : ι → ℝ}
variable {r R w : ℝ} {h p n : ℝ → ℝ}

theorem weighted_integrable (hh : ConcaveOn ℝ (Ici 0) h)
    (hw : 0 ≤ w) (hr : 0 < r) (hR : 0 < R) :
    IntervalIntegrable (fun x => h (w/x)) volume r R := by
  rcases hw.eq_or_lt with h0 | hpos
  · simp only [← h0, zero_div]
    exact intervalIntegrable_const
  have hc : ContinuousOn h (Ioi 0) := by
    simpa only [interior_Ici] using hh.continuousOn_interior
  have hp : ∀ x ∈ uIcc r R, 0 < x :=
    fun _ hx => lt_of_lt_of_le (lt_min hr hR) hx.1
  have hd : ContinuousOn (fun x : ℝ => w / x) (uIcc r R) :=
    continuousOn_const.div continuousOn_id (fun x hx => (hp x hx).ne')
  exact (hc.comp hd (fun x hx => div_pos hpos (hp x hx))).intervalIntegrable

theorem window_difference (hh : ConcaveOn ℝ (Ici 0) h) (hz : h 0 = 0)
    (hw : 0 ≤ w) (hr : 0 < r) (hR : 0 < R) :
    w * window h w R - w * window h w r =
    (∫ x in r..R, h (w/x)) - w * ∫ x in r..R, h x⁻¹ := by
  rcases hw.eq_or_lt with h0|hw
  · simp [← h0, hz]
  have I {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
      IntervalIntegrable (fun x : ℝ => h x⁻¹) volume u v := by
    simpa only [one_div] using weighted_integrable hh zero_le_one hu hv
  have e : (∫ x in r..R, h (w/x)) = w * ∫ x in r/w..R/w, h x⁻¹ := by
    simpa only [inv_div, smul_eq_mul] using integral_comp_div
      (a := r) (b := R) (fun t : ℝ => h t⁻¹) hw.ne'
  have k := integral_add_adjacent_intervals (I hr hR) (I hR (div_pos hR hw))
  have l := integral_add_adjacent_intervals (I hr (div_pos hr hw))
    (I (div_pos hr hw) (div_pos hR hw))
  rw [e,window,window,← mul_sub,← mul_sub]
  exact congrArg (w * ·) (by linarith only [k,l])

theorem correction_difference (hh : ConcaveOn ℝ (Ici 0) h) (hz : h 0 = 0)
    (ha : Weights a) (hr : 0 < r) (hR : 0 < R) :
    correction h a R - correction h a r =
    (∫ x in r..R, intensity h a x) - ∫ x in r..R, h x⁻¹ := by
  unfold correction intensity
  rw [← sum_sub_distrib]
  simp_rw [fun i => window_difference hh hz (ha.1 i) hr hR]
  rw [sum_sub_distrib, ← sum_mul,ha.2,one_mul]
  rw [integral_finsetSum (f := fun i x => h (a i/x))
    (fun i _ => weighted_integrable hh (ha.1 i) hr hR)]

/-- Under the two shape constraints the clipped drift gap increases with the radius. -/
theorem Mixing.gap_mono (M : Mixing a b) (ha : Weights a) (H : Shape p n)
    (hr : 0 < r) (hrR : r ≤ R) :
    correction (p-n) b r - correction (p-n) a r ≤
      correction (p-n) b R - correction (p-n) a R := by
  have hR := hr.trans_le hrR
  have hz : (p-n) 0 = 0 := by simp [H.p_zero,H.n_zero]
  have hi {v : ι → ℝ} (hv : Weights v) :
      IntervalIntegrable (intensity (p-n) v) volume r R := by
    have hi : intensity (p-n) v = ∑ i, (fun x : ℝ => (p-n) (v i / x)) := by
      funext x
      rw [Finset.sum_apply]
      rfl
    rw [hi]
    exact IntervalIntegrable.sum univ (fun i _ => weighted_integrable H.diff (hv.1 i) hr hR)
  have he : (∫ x in r..R, intensity (p-n) a x) ≤ ∫ x in r..R, intensity (p-n) b x := by
    apply integral_mono_on hrR (hi ha) (hi (M.image_weights ha))
    intro x hx
    obtain ⟨hp,hn⟩ := M.tails ha H (hr.trans_le hx.1)
    simpa only [intensity,Pi.sub_apply,sum_sub_distrib] using sub_le_sub hp hn
  linarith only [he,correction_difference H.diff hz ha hr hR,
    correction_difference H.diff hz (M.image_weights ha) hr hR]

/-- The two projected jump tail tests and every clipped compensation test. -/
def Tests (p n : ℝ → ℝ) (a b : ι → ℝ) (d : ℝ) : Prop :=
  (∀ x : ℝ, 0 < x → intensity p a x ≤ intensity p b x ∧ intensity n b x ≤ intensity n a x) ∧
    ∀ r : ℝ, 0 < r → d ≤ correction (p-n) b r - correction (p-n) a r

/-- For each admissible pair the sharp rate in the characteristic tests is a
difference of entropies multiplied by the asymmetry of the small jumps. -/
theorem Mixing.sharp (M : Mixing a b) (ha : Weights a) (H : Shape p n) :
    ∃ cp cn : ℝ, 0 ≤ cn ∧ cn ≤ cp ∧
      Tendsto (fun u => p u / u) atTop (𝓝 cp) ∧
      Tendsto (fun u => n u / u) atTop (𝓝 cn) ∧
      0 ≤ (cp-cn) * (entropy b - entropy a) ∧
      ∀ d : ℝ, Tests p n a b d ↔ d ≤ (cp-cn) * (entropy b - entropy a) := by
  obtain ⟨cp,cn,h0,hc,hp,hn⟩ := H.slopes
  have hl : Tendsto (fun u => (p-n) u / u) atTop (𝓝 (cp-cn)) := by
    simpa only [Pi.sub_apply,sub_div] using hp.sub hn
  have hw : (p-n) 0 = 0 := by simp [H.p_zero,H.n_zero]
  have fg : Tendsto (fun r => correction (p-n) b r - correction (p-n) a r)
      (𝓝[>] 0) (𝓝 ((cp-cn) * (entropy b - entropy a))) := by
    rw [mul_sub]
    exact (correction_limit H.diff hw hl (M.image_weights ha)).sub
      (correction_limit H.diff hw hl ha)
  refine ⟨cp,cn,h0,hc,hp,hn,mul_nonneg (sub_nonneg.mpr hc)
    (sub_nonneg.mpr (M.entropy_le ha)),?_⟩
  intro d
  constructor
  · intro h
    apply ge_of_tendsto fg
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact h.2 u hu
  · intro hd
    refine ⟨fun _ hx => M.tails ha H hx,?_⟩
    intro r hr
    apply hd.trans
    apply le_of_tendsto fg
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with u hu hul
    exact M.gap_mono ha H hu (le_of_lt hul)

theorem Mixing.zero_rate (M : Mixing a b) (ha : Weights a) (H : Shape p n) :
    Tests p n a b 0 := by
  obtain ⟨_,_,_,_,_,_,h,e⟩ := M.sharp ha H
  exact (e 0).mpr h

end LevyWeights

#print axioms LevyWeights.weighted_integrable
#print axioms LevyWeights.window_difference
#print axioms LevyWeights.correction_difference
#print axioms LevyWeights.Mixing.gap_mono
#print axioms LevyWeights.Tests
#print axioms LevyWeights.Mixing.sharp
#print axioms LevyWeights.Mixing.zero_rate
