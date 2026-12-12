import FosTest
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Fos

open Set MeasureTheory
open scoped ContDiff

private theorem segment_bound {f g : ℝ → ℝ} {x y C : ℝ}
    (hf : ∀ z, HasDerivAt f (g z) z)
    (hg : ∀ z ∈ uIcc x y, |g z| ≤ C) :
    |f y - f x| ≤ C * |y - x| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := g) (C := C) (s := uIcc x y)
    (fun z _ => (hf z).hasDerivWithinAt)
    (fun z hz => by rw [Real.norm_eq_abs]; exact hg z hz)
    (convex_uIcc x y) left_mem_uIcc right_mem_uIcc
  simpa only [Real.norm_eq_abs] using h

private theorem linear_error {f g k : ℝ → ℝ} {C x y : ℝ}
    (hf : ∀ z, HasDerivAt f (g z) z) (hg : ∀ z, HasDerivAt g (k z) z)
    (hC : 0 ≤ C) (hk : ∀ z ∈ uIcc x y, |k z| ≤ C) :
    |f y - (f x + g x * (y - x))| ≤ C * (y - x)^2 := by
  have hder : ∀ z, HasDerivAt (fun t => f t - (f x + g x * (t - x))) (g z - g x) z := by
    intro z
    have hlin : HasDerivAt (fun t => f x + g x * (t - x)) (g x) z := by
      simpa only [mul_one] using
        (((hasDerivAt_id' z).sub_const x).const_mul (g x)).const_add (f x)
    exact (hf z).sub hlin
  have hb : ∀ z ∈ uIcc x y, |g z - g x| ≤ C * |y - x| := by
    intro z hz
    exact (segment_bound (x := x) (y := z) hg
      (fun t ht => hk t (uIcc_subset_uIcc_left hz ht))).trans
        (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hz) hC)
  have h := segment_bound (g := fun z => g z - g x) hder hb
  rw [mul_assoc, ← sq, sq_abs] at h
  simpa using h

private theorem quadratic_error {f g k l : ℝ → ℝ} {C x y : ℝ}
    (hf : ∀ z, HasDerivAt f (g z) z) (hg : ∀ z, HasDerivAt g (k z) z)
    (hk : ∀ z, HasDerivAt k (l z) z) (hC : 0 ≤ C)
    (hl : ∀ z ∈ uIcc x y, |l z| ≤ C) :
    |f y - (f x + g x * (y - x) + k x / 2 * (y - x)^2)| ≤ C * |y - x|^3 := by
  have hder : ∀ z, HasDerivAt
      (fun t => f t - (f x + g x * (t - x) + k x / 2 * (t - x)^2))
      (g z - (g x + k x * (z - x))) z := by
    intro z
    have ht := (hasDerivAt_id' z).sub_const x
    have hlin : HasDerivAt (fun t => f x + g x * (t - x)) (g x) z := by
      simpa only [mul_one] using (ht.const_mul (g x)).const_add (f x)
    have hsq : HasDerivAt (fun t => k x / 2 * (t - x)^2) (k x * (z - x)) z := by
      apply ((ht.fun_pow 2).const_mul (k x / 2)).congr_deriv
      ring
    exact (hf z).sub (hlin.add hsq)
  have hb : ∀ z ∈ uIcc x y, |g z - (g x + k x * (z - x))| ≤ C * (y - x)^2 := by
    intro z hz
    exact (linear_error (x := x) (y := z) hg hk hC
      (fun t ht => hl t (uIcc_subset_uIcc_left hz ht))).trans
        (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (abs_sub_left_of_mem_uIcc hz)) hC)
  have h := segment_bound (g := fun z => g z - (g x + k x * (z - x))) hder hb
  rw [pow_succ _ 2, sq_abs, ← mul_assoc]
  simpa using h

private theorem linear_integral {h d : ℝ → ℝ}
    (hd : ∀ z, HasDerivAt h (d z) z) (cd : Continuous d)
    (h0 : h 0 = 0) (h1 : h 1 = 0) (hm : (∫ x in (0 : ℝ)..1, h x) = 1) :
    (∫ x in (0 : ℝ)..1, (1 / 2 - x) * d x) = 1 := by
  have hw : ∀ x : ℝ, HasDerivAt (fun t => 1 / 2 - t) (-1) x :=
    fun x => (hasDerivAt_id' x).const_sub (1 / 2)
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u' := fun _ => -1) (v' := d) (fun x _ => hw x) (fun x _ => hd x)
    (continuous_const.intervalIntegrable _ _) (cd.intervalIntegrable _ _)]
  simp [h0, h1, hm]

private theorem quadratic_integral {d e : ℝ → ℝ}
    (he : ∀ z, HasDerivAt d (e z) z) (ce : Continuous e)
    (hm : (∫ x in (0 : ℝ)..1, (1 / 2 - x) * d x) = 1) :
    (∫ x in (0 : ℝ)..1, x * (1 - x) * e x / 2) = -1 := by
  have hw : ∀ x : ℝ, HasDerivAt (fun t => t * (1 - t) / 2) (1 / 2 - x) x := by
    intro x
    apply (((hasDerivAt_id' x).fun_mul ((hasDerivAt_id' x).const_sub 1)).div_const 2).congr_deriv
    ring
  have cw : Continuous (fun t : ℝ => 1 / 2 - t) := continuous_const.sub continuous_id
  calc
    _ = ∫ x in (0 : ℝ)..1, x * (1 - x) / 2 * e x := by
      apply intervalIntegral.integral_congr
      intro x _
      ring
    _ = -1 := by
      rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u' := fun x => 1 / 2 - x) (v' := e) (fun x _ => hw x) (fun x _ => he x)
        (cw.intervalIntegrable _ _) (ce.intervalIntegrable _ _)]
      rw [hm]
      simp

private theorem smooth_test {h : ℝ → ℝ} (hs : ContDiff ℝ ∞ h)
    (hn : ∀ x, 0 ≤ h x) (hm : (∫ x in (0 : ℝ)..1, h x) = 1)
    (h0 : h 0 = 0) (h1 : h 1 = 0) :
    ∃ (d e : ℝ → ℝ) (C : ℝ), QuotaTest h d e C := by
  let d := deriv h
  let e := deriv d
  let l := deriv e
  have sd : ContDiff ℝ ∞ d := (contDiff_infty_iff_deriv.mp hs).2
  have se : ContDiff ℝ ∞ e := (contDiff_infty_iff_deriv.mp sd).2
  have sl : ContDiff ℝ ∞ l := (contDiff_infty_iff_deriv.mp se).2
  have hd : ∀ z, HasDerivAt h (d z) z :=
    fun z => ((contDiff_infty_iff_deriv.mp hs).1 z).hasDerivAt
  have he : ∀ z, HasDerivAt d (e z) z :=
    fun z => ((contDiff_infty_iff_deriv.mp sd).1 z).hasDerivAt
  have hl : ∀ z, HasDerivAt e (l z) z :=
    fun z => ((contDiff_infty_iff_deriv.mp se).1 z).hasDerivAt
  have hc : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuousOn se.continuous.continuousOn
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn sl.continuous.continuousOn
  let C := max 1 (max A B)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have be : ∀ z ∈ Icc (0 : ℝ) 1, |e z| ≤ C := by
    intro z hz
    rw [← Real.norm_eq_abs]
    exact (hA z hz).trans ((le_max_left A B).trans (le_max_right _ _))
  have bl : ∀ z ∈ Icc (0 : ℝ) 1, |l z| ≤ C := by
    intro z hz
    rw [← Real.norm_eq_abs]
    exact (hB z hz).trans ((le_max_right A B).trans (le_max_right _ _))
  have lin := linear_integral hd sd.continuous h0 h1 hm
  refine ⟨d, e, C, hC, hs.continuous, sd.continuous, se.continuous, hn, hm, lin,
    quadratic_integral he se.continuous lin, be, ?_, ?_⟩
  · intro x hx y hy
    exact linear_error hd he hC.le (fun z hz => be z (uIcc_subset_Icc hx hy hz))
  · intro x hx y hy
    exact quadratic_error hd he hl hC.le (fun z hz => bl z (uIcc_subset_Icc hx hy hz))

theorem local_test {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    ∃ (h d e : ℝ → ℝ) (C : ℝ), QuotaTest h d e C ∧ ∀ x : ℝ, x ∉ Set.Icc u v → h x = 0 := by
  let c := (u + v) / 2
  let b : ContDiffBump c := ⟨(v - u) / 4, (v - u) / 2, by linarith, by linarith⟩
  have hc : c ∈ Icc (0 : ℝ) 1 := by
    unfold c
    constructor <;> linarith
  let m := ∫ t in (0 : ℝ)..1, b t
  have mp : 0 < m := by
    exact intervalIntegral.integral_pos zero_lt_one b.continuous.continuousOn
      (fun x _ => b.nonneg' x) ⟨c, hc, b.pos_of_mem_ball (Metric.mem_ball_self b.rOut_pos)⟩
  let h : ℝ → ℝ := fun x => b x / m
  have hs : ContDiff ℝ ∞ h := (show ContDiff ℝ ∞ b from b.contDiff).div_const m
  have hn : ∀ x, 0 ≤ h x := fun x => div_nonneg (b.nonneg' x) mp.le
  have hm : (∫ x in (0 : ℝ)..1, h x) = 1 := by
    unfold h
    rw [intervalIntegral.integral_div]
    exact div_self mp.ne'
  have hz : ∀ x : ℝ, x ∉ Icc u v → h x = 0 := by
    intro x hx
    have hdist : b.rOut ≤ dist x c := by
      rw [Real.dist_eq]
      change (v - u) / 2 ≤ |x - (u + v) / 2|
      by_contra ht
      obtain ⟨ha, hb⟩ := abs_lt.mp (lt_of_not_ge ht)
      exact hx ⟨by linarith, by linarith⟩
    unfold h
    rw [b.zero_of_le_dist hdist, zero_div]
  obtain ⟨d, e, C, ht⟩ := smooth_test hs hn hm
    (hz 0 fun hx => hu.not_ge hx.1) (hz 1 fun hx => hv.not_ge hx.2)
  exact ⟨h, d, e, C, ht, hz⟩

end Fos

#print axioms Fos.local_test
