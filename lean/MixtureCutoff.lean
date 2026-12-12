import MixturePair

/-! A terminal chord condition makes the upper endpoint test sharp. -/
set_option autoImplicit false
noncomputable section
namespace DisjointMixture
open Set MeasureTheory

variable {ν η : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
variable {b μ t x y z : ℝ}

private theorem slope_forward (hc : Chords ν b)
    (hx : 0 < x) (hxy : x < y) (hy : y ≤ b) (hxz : x < z) (hz : z < b) :
    (b-z)*ν.real (Ioc x y) ≤ (y-x)*S ν z := by
  have h₁ : (b-x)*ν.real (Ioc x y) ≤ (y-x)*S ν x := by
    have h := hc x y hx hxy hy
    rw [← S_diff ν hxy.le] at h ⊢
    linarith only [h]
  have h₂ : (b-z)*S ν x ≤ (b-x)*S ν z := by
    have h := hc x z hx hxz hz.le
    rw [← S_diff ν hxz.le] at h
    linarith only [h]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (hxz.trans hz))
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hz.le),
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hxy.le)]

private theorem end_bound (hs : ∀ᵐ u ∂ν, u ∈ Icc 0 b)
    (ht : 0 < t) (h : Preserves ν b μ t) (hz : 0 < z) (hzb : z < b) :
    t*(z*μ-b^2)*S ν z ≤ μ*(b-z) := by
  have hb := hz.trans hzb
  have hpair := (score_pair ht hz hb).mp
    (h ⟨hz,hzb.le⟩ ⟨hb,le_rfl⟩ hzb.le)
  unfold scale at hpair
  rw [(ST_end hs).1, (ST_end hs).2] at hpair
  linarith only [hpair, mul_le_mul_of_nonneg_left (T_bounds hs z).2 (mul_pos ht hb).le]

theorem cutoff_necessary (hs : ∀ᵐ u ∂ν, u ∈ Icc 0 b) (hc : Chords ν b)
    (hm : 0 < μ) (ht : 0 < t) (h : Preserves ν b μ t) :
    Cutoff ν b μ t := by
  intro x y hx hxy hy
  let d := ν.real (Ioc x y)
  by_contra! hbad
  have hp : 0 < μ*(y-x) := mul_pos hm (sub_pos.mpr hxy)
  have hd : 0 < d := lt_of_le_of_ne measureReal_nonneg (by
    intro he
    change 0 = ν.real (Ioc x y) at he
    rw [← he, mul_zero] at hbad
    exact (not_lt_of_ge hp.le) hbad)
  change μ*(y-x) < t*b*(μ-b)*d at hbad
  have hth : (μ*(y-x)+t*b^2*d)/(t*μ*d) < b := by
    apply (div_lt_iff₀ (by positivity : 0 < t*μ*d)).mpr
    linarith only [hbad]
  obtain ⟨z, hz₁, hzb⟩ := exists_between (max_lt (hxy.trans_le hy) hth)
  obtain ⟨hxz, htz⟩ := max_lt_iff.mp hz₁
  have hz : μ*(y-x) < t*(z*μ-b^2)*d := by
    have hl := (div_lt_iff₀ (by positivity : 0 < t*μ*d)).mp htz
    linarith only [hl]
  have hk : 0 < t*(z*μ-b^2) := pos_of_mul_pos_left (hp.trans hz) hd.le
  have h₁ := mul_le_mul_of_nonneg_left (slope_forward hc hx hxy hy hxz hzb) hk.le
  have h₂ := mul_le_mul_of_nonneg_left (end_bound hs ht h (hx.trans hxz) hzb)
    (sub_nonneg.mpr hxy.le)
  have h₃ := mul_lt_mul_of_pos_left hz (sub_pos.mpr hzb)
  unfold d at h₃
  linarith only [h₁,h₂,h₃]

private theorem cutoff_algebra {d D H N s : ℝ}
    (hx : 0 < x) (hxy : x < y) (hy : y ≤ b) (hμ : b < μ) (ht : 0 < t)
    (hd : 0 ≤ d) (hs : 0 ≤ s) (hD : D = 1+t*s)
    (hlo : μ+t*(y*s) ≤ N) (hhi : N ≤ μ+t*(b*s))
    (hH : x*d ≤ H) (hch : (b-y)*d ≤ (y-x)*s)
    (hcut : t*b*(μ-b)*d ≤ μ*(y-x)) :
    N*(x*(D+t*d)) ≤ (N+t*H)*(y*D) := by
  have hxb := hxy.le.trans hy
  have hy0 := hx.trans hxy
  have hμ0 := (hy0.trans_le hy).trans hμ
  have hD0 : 0 ≤ D := hD.symm ▸ add_nonneg zero_le_one (mul_nonneg ht.le hs)
  have hdiff : N-y*D ≤ (μ-b)+(b-y)*D := by
    rw [hD]
    linarith only [hhi]
  have hN : μ+t*x*s ≤ N := by
    linarith only [hlo, mul_le_mul_of_nonneg_right hxy.le (mul_nonneg ht.le hs)]
  have hmain : t*x*d*(N-y*D) ≤ (y-x)*D*N := by
    calc
      _ ≤ t*x*d*((μ-b)+(b-y)*D) :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ ≤ μ*(y-x)+t*x*(y-x)*s*D := by
        linarith only [hcut, mul_le_mul_of_nonneg_left hxb
          (mul_nonneg (mul_nonneg ht.le hd) (sub_nonneg.mpr hμ.le)),
          mul_le_mul_of_nonneg_left hch (mul_nonneg (mul_pos ht hx).le hD0)]
      _ ≤ (y-x)*D*(μ+t*x*s) := by
        have hD1 : 1 ≤ D := by rw [hD]; exact le_add_of_nonneg_right (mul_nonneg ht.le hs)
        linarith only [mul_le_mul_of_nonneg_left hD1
          (mul_nonneg hμ0.le (sub_nonneg.mpr hxy.le))]
      _ ≤ (y-x)*D*N := mul_le_mul_of_nonneg_left hN
        (mul_nonneg (sub_nonneg.mpr hxy.le) hD0)
  linarith only [hmain,
    mul_le_mul_of_nonneg_left hH (mul_nonneg (mul_pos ht hy0).le hD0)]

theorem cutoff_sufficient (hs : ∀ᵐ u ∂ν, u ∈ Icc 0 b) (hc : Chords ν b)
    (hm : b < μ) (ht : 0 < t) (h : Cutoff ν b μ t) :
    Preserves ν b μ t := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with he | he
  · exact le_of_eq (congrArg _ he.symm)
  apply (score_pair ht hx.1 hy.1).mpr
  have hl := add_le_add_right (mul_le_mul_of_nonneg_left (T_bounds hs y).1 ht.le) μ
  have hu := add_le_add_right (mul_le_mul_of_nonneg_left (T_bounds hs y).2 ht.le) μ
  have hm' := cutoff_algebra hx.1 he hy.2 hm ht
    (show 0 ≤ ν.real (Ioc x y) from measureReal_nonneg) (S_bounds ν y).1 rfl hl hu
    (T_diff hs hxy).1 (hc x y hx.1 he hy.2) (h x y hx.1 he hy.2)
  rw [← S_diff ν hxy] at hm'
  unfold scale
  linarith only [hm']

theorem cutoff_iff (h : Split ν η b) (hc : Chords ν b) (ht : 0 < t) :
    DGMRL (mixture ν η t) ↔ Cutoff ν b (average η) t := by
  rw [transfer h ht]
  exact ⟨cutoff_necessary h.lower hc (h.pos.trans (average_gt h)) ht,
    cutoff_sufficient h.lower hc (average_gt h) ht⟩

theorem convex_iff (h : Split ν η b)
    (hc : ConvexOn ℝ (Icc 0 b) (fun x => ν.real (Iic x))) (ht : 0 < t) :
    DGMRL (mixture ν η t) ↔ Cutoff ν b (average η) t :=
  cutoff_iff h (convex_chords h.lower hc) ht

#print axioms cutoff_necessary
#print axioms cutoff_sufficient
#print axioms cutoff_iff
#print axioms convex_iff
end DisjointMixture
