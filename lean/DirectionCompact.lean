import DirectionEndpoint
import DirectionNear
import DirectionFar
import DirectionGap
import Mathlib.Topology.Order.Compact

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CriticalDirection
open Set

/-- Coordinates are the smaller scaled rate and the gap. -/
def zone : Set (ℝ × ℝ) := Icc (1/100) 1000000 ×ˢ Icc 1 16

def gain (p : ℝ × ℝ) : ℝ :=
  -first (p.1 + p.2) p.1 / first p.1 (p.1 + p.2)

private theorem domain {p : ℝ × ℝ} (hp : p ∈ zone) : 0 < p.1 ∧ p.1 < p.1+p.2 :=
  ⟨lt_of_lt_of_le (by norm_num) hp.1.1, lt_add_of_pos_right _ (one_pos.trans_le hp.2.1)⟩

private theorem first_cont {a b : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (ha : ContinuousAt a p) (hb : ContinuousAt b p) (hx : 0 < a p) (hy : 0 < b p) :
    ContinuousAt (fun q => first (a q) (b q)) p := by
  have hx' := hx.ne'
  have hy' := hy.ne'
  unfold first F Fp
  fun_prop (disch := positivity)

private theorem gain_cont : ContinuousOn gain zone := by
  intro p hp
  obtain ⟨hx, hxy⟩ := domain hp
  have hy := hx.trans hxy
  have hu : ContinuousAt (fun q : ℝ × ℝ => q.1+q.2) p := by fun_prop
  exact ((first_cont hu continuousAt_fst hy hx).neg.div
    (first_cont continuousAt_fst hu hx hy) (first_pos hx hxy.le).ne').continuousWithinAt

theorem outside {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (ho : (x, y-x) ∉ zone) : 0 < L (107/10) x y := by
  rw [← scaled_mul _ hx (hx.trans hxy)]
  refine mul_pos ?_ (mul_pos (F_pos hx) (F_pos (hx.trans hxy)))
  rcases le_total (y-x) 1 with hs | hs
  · exact small_gap hx hxy hs
  rcases le_total 16 (y-x) with hg | hg
  · exact large_gap hx hxy hg
  rcases le_total x (1/100) with h | h
  · exact near_pos hx h hxy hg
  rcases le_total 1000000 x with h' | h'
  · exact far_pos h' hxy hg
  exact False.elim (ho ⟨⟨h, h'⟩, hs, hg⟩)

private theorem criterion {x y c : ℝ} (hx : 0 < x) (hxy : x < y) :
    0 ≤ L c x y ↔ c * gain (x, y-x) ≤ 1 := by
  simp only [gain, L,
    show x + (y-x) = y by ring, ← mul_div_assoc]
  rw [div_le_iff₀ (first_pos hx hxy.le)]
  constructor <;> intro h <;> linarith

private theorem extend {x y c : ℝ} (hx : 0 < x) (hxy : x < y) (hc : 0 ≤ c)
    (hu : c ≤ 107/10) (ho : (x, y-x) ∉ zone) : 0 ≤ L c x y := by
  rcases le_total 0 (first y x) with h | h
  · exact add_nonneg (first_pos hx hxy.le).le (mul_nonneg hc h)
  exact (outside hx hxy ho).le.trans
    (add_le_add le_rfl (mul_le_mul_of_nonpos_right hu h))

private theorem test_max {p : ℝ × ℝ} (hm : IsMaxOn gain zone p)
    {c : ℝ} (hc : 0 ≤ c) (hu : c ≤ 107/10) (ht : c * gain p ≤ 1) : Feasible c := by
  intro x y hx hxy
  by_cases h : (x, y-x) ∈ zone
  · exact (criterion hx hxy).mpr ((mul_le_mul_of_nonneg_left (hm h) hc).trans ht)
  exact extend hx hxy hc hu h

theorem attained :
    ∃ p ∈ zone, IsMaxOn gain zone p ∧ 0 < gain p ∧ endpoint = 1 / gain p := by
  have hK : IsCompact zone := isCompact_Icc.prod isCompact_Icc
  have hne : zone.Nonempty := ⟨(1,1), by norm_num [zone]⟩
  obtain ⟨p, hp, hm⟩ := hK.exists_isMaxOn hne gain_cont
  have hhi : rightBound ≤ 107 / 10 := by norm_num [rightBound]
  have hr : 0 ≤ rightBound := by norm_num [rightBound]
  have hg : 1 < rightBound * gain p :=
    lt_of_not_ge (fun h => upper_fails (test_max hm hr hhi h))
  have hg' : 0 < gain p := by
    by_contra! h
    exact hg.not_ge ((mul_nonpos_of_nonneg_of_nonpos hr h).trans zero_le_one)
  refine ⟨p, hp, hm, hg', le_antisymm ?_ ?_⟩
  · obtain ⟨hx, hxz⟩ := domain hp
    have hc : Feasible endpoint := feasible_iff.mpr
      ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans endpoint_range.1, le_rfl⟩
    have hz := (criterion hx hxz).mp (hc _ _ hx hxz)
    apply (le_div_iff₀ hg').mpr
    simpa only [add_sub_cancel_left, Prod.mk.eta] using hz
  · have hle : 1 / gain p < rightBound := (div_lt_iff₀ hg').mpr hg
    exact (feasible_iff.mp (test_max hm (div_nonneg zero_le_one hg'.le)
      (hle.le.trans hhi) (div_mul_cancel₀ 1 hg'.ne').le)).2

theorem endpoint_touch :
    ∃ p ∈ zone, L endpoint p.1 (p.1+p.2) = 0 := by
  obtain ⟨p, hp, _, hgp, he⟩ := attained
  have h : endpoint * gain p = 1 := by rw [he, div_mul_cancel₀ _ hgp.ne']
  obtain ⟨hx, hxy⟩ := domain hp
  rw [gain, ← mul_div_assoc, div_eq_iff (first_pos hx hxy.le).ne'] at h
  refine ⟨p, hp, ?_⟩
  unfold L
  linarith only [h]

theorem endpoint_gt_one : 1 < endpoint := by
  obtain ⟨p, hp, he⟩ := endpoint_touch
  obtain ⟨hx, hxy⟩ := domain hp
  have h := mul_pos (slope_one hx hxy) (mul_pos (F_pos hx) (F_pos (hx.trans hxy)))
  rw [scaled_mul _ hx (hx.trans hxy)] at h
  have h' := first_pos hx hxy.le
  unfold L at he h
  have hneg : first (p.1+p.2) p.1 < 0 := by
    by_contra! hb
    linarith only [he, h', mul_nonneg endpoint_range.1 hb]
  apply lt_of_not_ge
  intro hc
  linarith only [h, he, mul_le_mul_of_nonpos_right hc hneg.le]

#print axioms zone
#print axioms gain
#print axioms outside
#print axioms attained
#print axioms endpoint_touch
#print axioms endpoint_gt_one
end CriticalDirection
