import StableScore
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Field

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace StableModes

open Set Filter Real
open scoped Topology

/-- Inverse of x ↦ exp (-c x) on the positive half-line. -/
def back (c y : ℝ) := -log y / c

/-- Density after y = exp (-c x). Only its restriction to y > 0 is used. -/
def powerDensity (c : ℝ) (f : ℝ → ℝ) (y : ℝ) := f (back c y) / (c*y)

/-- A boundary peak at zero, followed by exactly one valley and one inner peak. -/
def Bimodal (q : ℝ → ℝ) : Prop :=
  Tendsto q (𝓝[>] 0) atTop ∧ Tendsto q atTop (𝓝 0) ∧
    ∃ v m : ℝ, 0 < v ∧ v < m ∧ StrictAntiOn q (Ioc 0 v) ∧
      StrictMonoOn q (Icc v m) ∧ StrictAntiOn q (Ici m)

theorem density_eq {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (f : ℝ → ℝ) :
    powerDensity c f y = tilt c f (back c y) / c := by
  have a : c * back c y = -log y := by rw [back,mul_div_cancel₀ _ hc.ne']
  rw [powerDensity, tilt, a, exp_neg, exp_log hy]
  field_simp

private theorem back_anti {c : ℝ} (hc : 0 < c) : StrictAntiOn (back c) (Ioi 0) := by
  intro x hx y _ xy
  exact (div_lt_div_iff_of_pos_right hc).mpr (neg_lt_neg (log_lt_log hx xy))

private theorem at_turn {c : ℝ} (hc : 0 < c) (t : ℝ) : back c (exp (-(c*t))) = t := by
  rw [back, log_exp, neg_neg, mul_div_cancel_left₀ _ hc.ne']

private theorem transport_lt {c x y : ℝ} {f : ℝ → ℝ} (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (h : tilt c f (back c x) < tilt c f (back c y)) :
    powerDensity c f x < powerDensity c f y := by
  rw [density_eq hc hx,density_eq hc hy]
  exact (div_lt_div_iff_of_pos_right hc).mpr h

theorem power_bimodal {f : ℝ → ℝ} {u : ℕ → ℝ → ℝ}
    (hu : ∀ n, Built (u n)) (hl : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (ha : AnalyticOnNhd ℝ f univ) (hp : ∀ x, 0 < f x)
    {c : ℝ} (hc : 0 < c) (hcrit : c < threshold f)
    (hleft : Tendsto (tilt c f) atBot (𝓝 0))
    (hright : Tendsto (tilt c f) atTop atTop) : Bimodal (powerDensity c f) := by
  have bot : Tendsto (back c) (𝓝[>] 0) atTop :=
    (tendsto_div_const_atTop_of_pos hc).mpr
      (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero)
  have top : Tendsto (back c) atTop atBot :=
    (tendsto_div_const_atBot_of_pos hc).mpr
      (tendsto_neg_atTop_atBot.comp tendsto_log_atTop)
  refine ⟨?_,?_,?_⟩
  · have t : Tendsto (fun y => tilt c f (back c y) / c) (𝓝[>] 0) atTop :=
      (tendsto_div_const_atTop_of_pos hc).mpr (hright.comp bot)
    refine t.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (density_eq hc hy f).symm
  · have t : Tendsto (fun y => tilt c f (back c y) / c) atTop (𝓝 (0 / c)) :=
      (hleft.comp top).div_const c
    rw [zero_div] at t
    refine t.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact (density_eq hc hy f).symm
  obtain ⟨a,b,ab,ha',hm,hb⟩ := exceptional hu hl ha hp hc hcrit hleft hright
  let v := exp (-(c*b))
  let m := exp (-(c*a))
  have vp : 0 < v := exp_pos _
  have mp : 0 < m := exp_pos _
  have vm : v < m := exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left ab hc))
  have bv : back c v = b := at_turn hc b
  have am : back c m = a := at_turn hc a
  have ant := (back_anti hc).antitoneOn
  refine ⟨v,m,vp,vm,?_,?_,?_⟩
  · intro x hx y hy xy
    apply transport_lt hc hy.1 hx.1
    apply hb _ _ (back_anti hc hx.1 hy.1 xy)
    · exact bv.ge.trans (ant hy.1 vp hy.2)
    · exact bv.ge.trans (ant hx.1 vp hx.2)
  · have bounds : ∀ z ∈ Icc v m, back c z ∈ Icc a b := by
      intro z hz
      have p := vp.trans_le hz.1
      exact ⟨am.ge.trans (ant p mp hz.2),(ant vp p hz.1).trans bv.le⟩
    intro x hx y hy xy
    have px := vp.trans_le hx.1
    have py := vp.trans_le hy.1
    exact transport_lt hc px py (hm (bounds y hy) (bounds x hx) (back_anti hc px py xy))
  · intro x hx y hy xy
    have px := mp.trans_le hx
    have py := mp.trans_le hy
    exact transport_lt hc py px
      (ha' ((ant mp py hy).trans am.le) ((ant mp px hx).trans am.le) (back_anti hc px py xy))


end StableModes

#print axioms StableModes.back
#print axioms StableModes.powerDensity
#print axioms StableModes.Bimodal
#print axioms StableModes.density_eq
#print axioms StableModes.power_bimodal
