import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

open MeasureTheory Set

namespace HermiteDeficit

noncomputable def hermiteKernel (s z : ℝ) : ℝ :=
  (1 - z) * Real.exp (-z * s)

/-- Normalized second-order exponential remainder, including the value at zero. -/
noncomputable def F (s : ℝ) : ℝ :=
  2 * ∫ z in (0 : ℝ)..1, hermiteKernel s z

theorem hermiteKernel_integrable (s : ℝ) :
    IntervalIntegrable (hermiteKernel s) volume 0 1 := by
  have h : Continuous (hermiteKernel s) := by
    unfold hermiteKernel
    fun_prop
  exact h.intervalIntegrable 0 1

theorem F_zero : F 0 = 1 := by
  have hd (z : ℝ) : HasDerivAt (fun y : ℝ => y * (2 - y)) (2 * hermiteKernel 0 z) z := by
    have hi : HasDerivAt (fun y : ℝ => y) 1 z := hasDerivAt_id z
    refine (hi.mul (hi.const_sub 2)).congr_deriv ?_
    simp only [hermiteKernel, mul_zero, Real.exp_zero]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => hd z) ((hermiteKernel_integrable 0).const_mul 2)
  rw [intervalIntegral.integral_const_mul] at h
  exact h.trans (by ring)

/-- Multiplying through by the square keeps the identity valid at zero. -/
theorem F_mul_sq (s : ℝ) : F s * s ^ 2 = 2 * (Real.exp (-s) - 1 + s) := by
  have hd (z : ℝ) : HasDerivAt
      (fun y : ℝ => (1 - (1 - y) * s) * Real.exp (-y * s))
      (s ^ 2 * hermiteKernel s z) z := by
    have hi : HasDerivAt (fun y : ℝ => y) 1 z := hasDerivAt_id z
    have hn : HasDerivAt (fun y : ℝ => -y) (-1) z := hi.neg
    refine ((((hi.const_sub 1).mul_const s).const_sub 1).mul
      (hn.mul_const s).exp).congr_deriv ?_
    unfold hermiteKernel
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => hd z) ((hermiteKernel_integrable s).const_mul (s ^ 2))
  rw [intervalIntegral.integral_const_mul] at h
  unfold F
  rw [mul_assoc, mul_comm _ (s ^ 2), h]
  simp only [sub_self, zero_mul, sub_zero, one_mul, neg_mul, Real.exp_zero, mul_one, neg_zero]
  ring

theorem F_eq_of_ne_zero {s : ℝ} (hs : s ≠ 0) :
    F s = 2 * (Real.exp (-s) - 1 + s) / s ^ 2 :=
  (eq_div_iff (pow_ne_zero 2 hs)).mpr (F_mul_sq s)

theorem F_nonneg (s : ℝ) : 0 ≤ F s := by
  unfold F
  refine mul_nonneg zero_le_two (intervalIntegral.integral_nonneg zero_le_one ?_)
  intro z hz
  exact mul_nonneg (sub_nonneg.mpr hz.2) (Real.exp_pos _).le

theorem convexOn_F_mul (x : ℝ) : ConvexOn ℝ univ (fun τ : ℝ => F (τ * x)) := by
  refine ⟨convex_univ, ?_⟩
  intro u _ v _ a b ha hb hab
  simp only [smul_eq_mul, F]
  have hu := (hermiteKernel_integrable (u * x)).const_mul a
  have hv := (hermiteKernel_integrable (v * x)).const_mul b
  have h := intervalIntegral.integral_mono_on zero_le_one
    (hermiteKernel_integrable ((a * u + b * v) * x)) (hu.add hv) (by
      intro z hz
      have he := convexOn_exp.2 (mem_univ (-z * (u * x))) (mem_univ (-z * (v * x)))
        ha hb hab
      simp only [smul_eq_mul] at he
      unfold hermiteKernel
      rw [show -z * ((a * u + b * v) * x) = a * (-z * (u * x)) + b * (-z * (v * x))
        by ring]
      exact (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hz.2)).trans_eq (by ring))
  rw [intervalIntegral.integral_add hu hv, intervalIntegral.integral_const_mul a,
    intervalIntegral.integral_const_mul b] at h
  exact (mul_le_mul_of_nonneg_left h zero_le_two).trans_eq (by ring)

theorem continuous_F : Continuous F := by
  have h : ConvexOn ℝ univ F := by simpa only [mul_one] using convexOn_F_mul 1
  exact continuousOn_univ.mp (h.continuousOn isOpen_univ)

/-- A common bound at both endpoints transfers to the closed interval.
Only the endpoint integrands need to be assumed integrable. -/
theorem F_integral_endpoint {α : Type*} [MeasurableSpace α] {ν : Measure α} {P : α → ℝ}
    (hP : AEMeasurable P ν) {u v τ C : ℝ} (hτ : τ ∈ Icc u v)
    (hu : Integrable (fun y => F (u * P y) * P y ^ 2) ν)
    (hv : Integrable (fun y => F (v * P y) * P y ^ 2) ν)
    (hlu : (∫ y, F (u * P y) * P y ^ 2 ∂ν) ≤ C)
    (hlv : (∫ y, F (v * P y) * P y ^ 2 ∂ν) ≤ C) :
    Integrable (fun y => F (τ * P y) * P y ^ 2) ν ∧
      (∫ y, F (τ * P y) * P y ^ 2 ∂ν) ≤ C := by
  obtain ⟨a, b, ha, hb, hab, heq⟩ := Icc_subset_segment hτ
  let g (t : ℝ) (y : α) := F (t * P y) * P y ^ 2
  have hbound (y : α) : g τ y ≤ a * g u y + b * g v y := by
    have hc := (convexOn_F_mul (P y)).2 (mem_univ u) (mem_univ v) ha hb hab
    rw [heq] at hc
    simp only [smul_eq_mul] at hc
    unfold g
    exact (mul_le_mul_of_nonneg_right hc (sq_nonneg (P y))).trans_eq (by ring)
  have hsum : Integrable (fun y => a * g u y + b * g v y) ν :=
    (hu.const_mul a).add (hv.const_mul b)
  have hm : AEMeasurable (g τ) ν :=
    (continuous_F.measurable.comp_aemeasurable (hP.const_mul τ)).mul (hP.pow_const (2 : ℕ))
  have hi : Integrable (g τ) ν := hsum.mono_nonneg hm.aestronglyMeasurable
    (ae_of_all ν fun y => mul_nonneg (F_nonneg _) (sq_nonneg (P y))) (ae_of_all ν hbound)
  refine ⟨hi, (integral_mono hi hsum hbound).trans ?_⟩
  have hau : Integrable (fun y => a * g u y) ν := hu.const_mul a
  have hbv : Integrable (fun y => b * g v y) ν := hv.const_mul b
  rw [integral_add hau hbv, integral_const_mul a, integral_const_mul b]
  exact (add_le_add (mul_le_mul_of_nonneg_left hlu ha)
    (mul_le_mul_of_nonneg_left hlv hb)).trans_eq (by rw [← add_mul, hab, one_mul])


end HermiteDeficit
