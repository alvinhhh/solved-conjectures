import MixtureFacts
import MixtureTransfer

/-! For ordered supports the upper law enters the lower interval only through
its mean. A weighted interval bound decides whether any interior odds work. -/
set_option autoImplicit false
noncomputable section
namespace DisjointMixture
open MeasureTheory Set

variable {ν η : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
variable {b μ t x y : ℝ}

theorem scale_pos (ν : Measure ℝ) {x t : ℝ} (ht : 0 < t) (hx : 0 < x) :
    0 < scale ν t x :=
  mul_pos hx (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht.le measureReal_nonneg))

omit [IsProbabilityMeasure ν] in
theorem score_pair (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    score ν μ t y ≤ score ν μ t x ↔
      (μ + t*T ν y)*scale ν t x ≤ (μ + t*T ν x)*scale ν t y :=
  div_le_div_iff₀ (scale_pos ν ht hy) (scale_pos ν ht hx)

theorem mean_test (hs : ∀ᵐ u ∂ν, u ∈ Icc 0 b) (hm : 0 < μ) (ht : 0 < t) :
    Preserves ν b μ t ↔ MeanTest ν b μ t := by
  constructor
  · intro h x y hx hxy hy hshrink
    have hpair := (score_pair ht hx (hx.trans hxy)).mp
      (h ⟨hx, hxy.le.trans hy⟩ ⟨hx.trans hxy, hy⟩ hxy.le)
    apply (le_div_iff₀ (sub_pos.mpr hshrink)).mpr
    linarith only [hpair]
  · intro h x hx y hy hxy
    rcases hxy.eq_or_lt with he | he
    · exact le_of_eq (congrArg _ he.symm)
    apply (score_pair ht hx.1 hy.1).mpr
    by_cases hshrink : scale ν t y < scale ν t x
    · have hpair := (le_div_iff₀ (sub_pos.mpr hshrink)).mp (h x y hx.1 he hy.2 hshrink)
      linarith only [hpair]
    · have hT := (T_diff hs hxy).1
      have hn : 0 ≤ T ν y :=
        (mul_nonneg hy.1.le (S_bounds ν y).1).trans (T_bounds hs y).1
      have hle : T ν y ≤ T ν x := sub_nonneg.mp
        ((mul_nonneg hx.1.le measureReal_nonneg).trans hT)
      exact mul_le_mul (add_le_add_right (mul_le_mul_of_nonneg_left hle ht.le) μ)
        (le_of_not_gt hshrink) (scale_pos ν ht hx.1).le
        (add_nonneg hm.le (mul_nonneg ht.le (hn.trans hle)))

theorem ordered_test (h : Split ν η b) (ht : 0 < t) :
    DGMRL (mixture ν η t) ↔ MeanTest ν b (average η) t :=
  (transfer h ht).trans (mean_test h.lower (h.pos.trans (average_gt h)) ht)

theorem preserves_small (hs : ∀ᵐ u ∂ν, u ∈ Icc 0 b) (hm : 0 < μ)
    {K : ℝ} (bound : ∀ x y : ℝ, 0 < x → x < y → y ≤ b →
      x * ν.real (Ioc x y) ≤ K*(y-x)) (ht : 0 < t) (hk : t*K ≤ 1) :
    Preserves ν b μ t := by
  apply (mean_test hs hm ht).mpr
  intro x y hx hxy hy hbad
  have a : t*(x*ν.real (Ioc x y)) ≤ y-x := by
    calc
      _ ≤ t*(K*(y-x)) := mul_le_mul_of_nonneg_left (bound x y hx hxy hy) ht.le
      _ = t*K*(y-x) := by ring
      _ ≤ 1*(y-x) := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hxy.le)
      _ = y-x := one_mul _
  rw [← S_diff ν hxy.le] at a
  have hb := mul_nonneg (sub_nonneg.mpr hxy.le) (mul_nonneg ht.le (S_bounds ν y).1)
  unfold scale at hbad
  linarith only [a, hb, hbad]

private theorem bound_algebra {d D H N R : ℝ}
    (hx : 0 < x) (hxy : x < y) (ht : 0 < t)
    (hd : 0 ≤ d) (hD : 0 ≤ D) (hD' : D ≤ 1+t) (hH : H ≤ y*d)
    (hN : μ-b ≤ N-y*D) (hR : N+t*y*d ≤ R) (hr : 0 ≤ R)
    (hpair : N*(x*(D+t*d)) ≤ (N+t*H)*(y*D)) :
    t*(μ-b)*(x*d) ≤ (1+t)*R*(y-x) := by
  have l := mul_le_mul_of_nonneg_right hH
    (mul_nonneg (mul_nonneg ht.le (hx.trans hxy).le) hD)
  calc
    _ ≤ t*(N-y*D)*(x*d) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hN ht.le) (mul_nonneg hx.le hd)
    _ ≤ D*(N+t*y*d)*(y-x) := by linarith only [hpair, l]
    _ ≤ (1+t)*R*(y-x) := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hR hD).trans (mul_le_mul_of_nonneg_right hD' hr))
      (sub_nonneg.mpr hxy.le)

theorem bound_necessary (hs : ∀ᵐ u ∂ν, u ∈ Icc 0 b)
    (hb : 0 < b) (hm : b < μ) (ht : 0 < t) (h : Preserves ν b μ t) :
    Bounded ν b := by
  have ha : 0 < t*(μ-b) := mul_pos ht (sub_pos.mpr hm)
  have hR : 0 < μ+t*b := add_pos (hb.trans hm) (mul_pos ht hb)
  refine ⟨(1+t)*(μ+t*b)/(t*(μ-b)), by positivity, ?_⟩
  intro x y hx hxy hy
  let d := ν.real (Ioc x y)
  let D := 1+t*S ν y
  let N := μ+t*T ν y
  have hd : 0 ≤ d := measureReal_nonneg
  have hD : 0 ≤ D := add_nonneg zero_le_one (mul_nonneg ht.le (S_bounds ν y).1)
  have hD' : D ≤ 1+t := by
    unfold D
    linarith only [mul_le_mul_of_nonneg_left (S_bounds ν y).2 ht.le]
  have hN : μ-b ≤ N-y*D := by
    unfold N D
    linarith only [hy, mul_le_mul_of_nonneg_left (T_bounds hs y).1 ht.le]
  have hadd : S ν x = S ν y + d := by
    unfold d
    linarith only [S_diff ν hxy.le]
  have hR' : N+t*y*d ≤ μ+t*b := by
    have hsx : S ν y + d ≤ 1 := hadd ▸ (S_bounds ν x).2
    have hbnd : T ν y + y*d ≤ b := by
      linarith only [(T_bounds hs y).2, mul_le_mul_of_nonneg_right hy hd,
        mul_le_mul_of_nonneg_left hsx hb.le]
    unfold N
    linarith only [mul_le_mul_of_nonneg_left hbnd ht.le]
  have he : N*(x*(D+t*d)) ≤ (N+t*(T ν x-T ν y))*(y*D) := by
    have hp := (score_pair ht hx (hx.trans hxy)).mp
      (h ⟨hx, hxy.le.trans hy⟩ ⟨hx.trans hxy,hy⟩ hxy.le)
    unfold scale at hp
    rw [hadd] at hp
    unfold N D
    linarith only [hp]
  rw [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm _ (t*(μ-b))]
  exact bound_algebra hx hxy ht hd hD hD' (T_diff hs hxy.le).2 hN hR' hR.le he

theorem odds_exist (h : Split ν η b) :
    (∃ t : ℝ, 0 < t ∧ DGMRL (mixture ν η t)) ↔ Bounded ν b := by
  constructor
  · rintro ⟨t, ht, hp⟩
    exact bound_necessary h.lower h.pos (average_gt h) ht ((transfer h ht).mp hp)
  · rintro ⟨K,hK,hb⟩
    have ht : 0 < 1/(1+K) := by positivity
    refine ⟨_, ht, (transfer h ht).mpr
      (preserves_small h.lower (h.pos.trans (average_gt h)) hb ht ?_)⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 1+K)]
    linarith

#print axioms scale_pos
#print axioms score_pair
#print axioms mean_test
#print axioms ordered_test
#print axioms preserves_small
#print axioms bound_necessary
#print axioms odds_exist
end DisjointMixture
