import StableShape
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace StableModes

open Set Filter Real
open scoped Topology

def score (f : ℝ → ℝ) (x : ℝ) := -deriv f x / f x

def threshold (f : ℝ → ℝ) := sSup (range (score f))

def tiltSlope (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  exp (c*x) * (c*f x + deriv f x)

theorem slope_tilt {f : ℝ → ℝ} (ha : AnalyticOnNhd ℝ f univ) (c x : ℝ) :
    HasDerivAt (tilt c f) (tiltSlope c f x) x := by
  have hh := (((hasDerivAt_id' x).const_mul c).exp).mul
    (ha x (mem_univ x)).differentiableAt.hasDerivAt
  unfold tilt tiltSlope
  convert hh using 1
  ring

theorem analytic_tilt {f : ℝ → ℝ} (ha : AnalyticOnNhd ℝ f univ) (c : ℝ) :
    AnalyticOnNhd ℝ (tilt c f) univ := by
  have hm : AnalyticOnNhd ℝ (fun x : ℝ => c*x) univ :=
    analyticOnNhd_const.mul analyticOnNhd_id
  exact hm.rexp.mul ha

theorem slope_negative_iff {f : ℝ → ℝ} (hp : ∀ x, 0 < f x) (c x : ℝ) :
    tiltSlope c f x < 0 ↔ c < score f x := by
  unfold tiltSlope score
  rw [lt_div_iff₀ (hp x)]
  have h := (mul_lt_mul_iff_right₀ (exp_pos (c*x)) :
    exp (c*x) * (c*f x + deriv f x) < exp (c*x) * 0 ↔ c*f x + deriv f x < 0)
  rw [mul_zero] at h
  exact h.trans (by constructor <;> intro he <;> linarith)

theorem score_interval {f : ℝ → ℝ} {u : ℕ → ℝ → ℝ}
    (hu : ∀ n, Built (u n)) (hl : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (ha : AnalyticOnNhd ℝ f univ) (hp : ∀ x, 0 < f x)
    {x y z v : ℝ} (xy : x < y) (yz : y < z)
    (hv : 0 ≤ v) (hx : v < score f x) (hz : v < score f z) : v < score f y := by
  obtain ⟨c,vc,cm⟩ := exists_between (lt_min hx hz)
  have hs := tilt_derivative_sign hu hl (hv.trans vc.le) (slope_tilt ha c)
  have a := (slope_negative_iff hp c x).mpr (lt_min_iff.mp cm).1
  have b := (slope_negative_iff hp c z).mpr (lt_min_iff.mp cm).2
  by_contra! h
  have e := (div_lt_iff₀ (hp y)).mp (show -deriv f y / f y < c from h.trans_lt vc)
  have h' : 0 < tiltSlope c f y :=
    mul_pos (exp_pos _) (by linarith)
  exact b.not_ge (hs xy yz a h')

private theorem left_rise {g d : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (d x) x)
    (hp : ∀ x, 0 < g x) (h : Tendsto g atBot (𝓝 0)) (t : ℝ) :
    ∃ l < t, 0 < d l := by
  obtain ⟨x,hx,xt⟩ := ((h.eventually (gt_mem_nhds (hp t))).and
    (eventually_lt_atBot t)).exists
  obtain ⟨l,hl,e⟩ := exists_hasDerivAt_eq_slope g d xt
    (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => hd y)
  exact ⟨l,hl.2,e.symm ▸ div_pos (sub_pos.mpr hx) (sub_pos.mpr xt)⟩

theorem exceptional {f : ℝ → ℝ} {u : ℕ → ℝ → ℝ}
    (hu : ∀ n, Built (u n)) (hl : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (ha : AnalyticOnNhd ℝ f univ) (hp : ∀ x, 0 < f x)
    {c : ℝ} (hc : 0 < c) (hcrit : c < threshold f)
    (hleft : Tendsto (tilt c f) atBot (𝓝 0))
    (hright : Tendsto (tilt c f) atTop atTop) : TwoTurns (tilt c f) := by
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := exists_lt_of_lt_csSup (range_nonempty (score f)) hcrit
  have hd := slope_tilt ha c
  obtain ⟨l,lt,hpos⟩ := left_rise hd (fun x => mul_pos (exp_pos _) (hp x)) hleft t
  obtain ⟨y,hy,ty⟩ := ((hright.eventually_gt_atTop (tilt c f t)).and
    (eventually_gt_atTop t)).exists
  obtain ⟨r,hr,e⟩ := exists_hasDerivAt_eq_slope (tilt c f) (tiltSlope c f) ty
    (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
  refine two_turns hd (analytic_tilt ha c) (tilt_derivative_sign hu hl hc.le hd)
    lt hr.1 hpos ((slope_negative_iff hp c t).mpr ht) ?_
  rw [e]
  exact div_pos (sub_pos.mpr hy) (sub_pos.mpr ty)

theorem past_threshold {f : ℝ → ℝ} (ha : AnalyticOnNhd ℝ f univ) (hp : ∀ x, 0 < f x)
    (hb : BddAbove (range (score f))) {c : ℝ} (hcrit : threshold f ≤ c)
    (hleft : Tendsto (tilt c f) atBot (𝓝 0)) :
    StrictMono (tilt c f) := by
  have hd := slope_tilt ha c
  obtain ⟨l,_,hl⟩ := left_rise hd (fun x => mul_pos (exp_pos _) (hp x)) hleft 0
  apply increasing hd (analytic_tilt ha c) ⟨l,hl.ne'⟩
  intro x
  exact le_of_not_gt fun h => ((le_csSup hb (mem_range_self x)).trans hcrit).not_gt
    ((slope_negative_iff hp c x).mp h)

theorem below_tail {f : ℝ → ℝ} {u : ℕ → ℝ → ℝ}
    (hu : ∀ n, Built (u n)) (hl : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (ha : AnalyticOnNhd ℝ f univ) (hp : ∀ x, 0 < f x)
    {c : ℝ} (hc : 0 ≤ c)
    (hleft : Tendsto (tilt c f) atBot (𝓝 0))
    (hdrop : ∀ x, ∃ t > x, ∃ y > t, tilt c f y < tilt c f t) : OnePeak (tilt c f) := by
  have hd := slope_tilt ha c
  have hr : ∀ x, ∃ y > x, tiltSlope c f y < 0 := by
    intro x
    obtain ⟨t,xt,z,tz,hz⟩ := hdrop x
    obtain ⟨y,hy,e⟩ := exists_hasDerivAt_eq_slope (tilt c f) (tiltSlope c f) tz
      (fun w _ => (hd w).continuousAt.continuousWithinAt) (fun w _ => hd w)
    refine ⟨y,xt.trans hy.1,?_⟩
    rw [e]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hz) (sub_pos.mpr tz)
  obtain ⟨t,_,tm⟩ := hr 0
  obtain ⟨l,lt,lp⟩ := left_rise hd (fun x => mul_pos (exp_pos _) (hp x)) hleft t
  exact one_peak hd (analytic_tilt ha c) (tilt_derivative_sign hu hl hc hd) lt lp tm hr


end StableModes

#print axioms StableModes.score
#print axioms StableModes.threshold
#print axioms StableModes.tiltSlope
#print axioms StableModes.slope_tilt
#print axioms StableModes.analytic_tilt
#print axioms StableModes.slope_negative_iff
#print axioms StableModes.score_interval
#print axioms StableModes.exceptional
#print axioms StableModes.past_threshold
#print axioms StableModes.below_tail
