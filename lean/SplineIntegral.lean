import SplineModel
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace SplineBounds

open Set MeasureTheory

theorem integrate_cubic {F f : ℝ → ℝ} (hF : Geometry F) {r s : ℝ}
    (hd : ∀ t ∈ I, HasDerivAt F (r + s * t ^ 2) t)
    {a b c d : ℝ} (hf : ∀ t ∈ I, f (F t) = poly a b c d t) :
    IntervalIntegrable f volume 0 1 ∧
      (∫ t in (0 : ℝ)..1, f t) =
        r * (a + b / 2 + c / 3 + d / 4) +
          s * (a / 3 + b / 4 + c / 5 + d / 6) := by
  have hI : uIcc (0 : ℝ) 1 = I := uIcc_of_le zero_le_one
  have hinside (t : ℝ)
      (ht : t ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1)) : t ∈ I := by
    apply Ioo_subset_Icc_self
    simpa only [min_eq_left zero_le_one, max_eq_right zero_le_one] using ht
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (r + s * t ^ 2) t := by
    simpa only [hI] using hd
  have hcontF : ContinuousOn F (uIcc (0 : ℝ) 1) := HasDerivAt.continuousOn hderiv
  have hinterior : ∀ t ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
      HasDerivAt F (r + s * t ^ 2) t := fun t ht => hd t (hinside t ht)
  have hnonneg : ∀ t ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
      0 ≤ r + s * t ^ 2 := by
    intro t ht
    obtain ⟨v, hv, hvderiv⟩ := hF.regular t (hinside t ht)
    rw [(hinterior t ht).unique hvderiv]
    exact hv.le
  let P : ℝ → ℝ := fun t => poly a b c d t * (r + s * t ^ 2)
  have hP : Continuous P := by
    dsimp [P, poly]
    fun_prop
  have hPint : IntervalIntegrable P volume 0 1 := hP.intervalIntegrable 0 1
  have hcomp : EqOn (fun t => (f ∘ F) t * (r + s * t ^ 2)) P I := by
    intro t ht
    dsimp [P, Function.comp_def]
    rw [hf t ht]
  have hcompint :
      IntervalIntegrable (fun t => (f ∘ F) t * (r + s * t ^ 2)) volume 0 1 := by
    apply hPint.congr
    intro t ht
    have hit : t ∈ I := by
      rw [← hI]
      exact uIoc_subset_uIcc ht
    exact (hcomp hit).symm
  have hfint : IntervalIntegrable f volume (F 0) (F 1) :=
    (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
      hcontF hinterior hnonneg).mp hcompint
  have hchange := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := f) hcontF hinterior hnonneg
  let A : ℝ → ℝ := fun t =>
    r * (a * t + b / 2 * t ^ 2 + c / 3 * t ^ 3 + d / 4 * t ^ 4) +
      s * (a / 3 * t ^ 3 + b / 4 * t ^ 4 + c / 5 * t ^ 5 + d / 6 * t ^ 6)
  have hprimitive (t : ℝ) : HasDerivAt A (P t) t := by
    have ht1 := (hasDerivAt_id t).const_mul a
    have ht2 := (hasDerivAt_pow 2 t).const_mul (b / 2)
    have ht3 := (hasDerivAt_pow 3 t).const_mul (c / 3)
    have ht4 := (hasDerivAt_pow 4 t).const_mul (d / 4)
    have hs3 := (hasDerivAt_pow 3 t).const_mul (a / 3)
    have hs4 := (hasDerivAt_pow 4 t).const_mul (b / 4)
    have hs5 := (hasDerivAt_pow 5 t).const_mul (c / 5)
    have hs6 := (hasDerivAt_pow 6 t).const_mul (d / 6)
    convert ((((ht1.add ht2).add ht3).add ht4).const_mul r).add
      ((((hs3.add hs4).add hs5).add hs6).const_mul s) using 1
    all_goals first | rfl | (norm_num [P, poly]; ring)
  refine ⟨by simpa only [hF.zero, hF.one] using hfint, ?_⟩
  calc
    (∫ t in (0 : ℝ)..1, f t) =
        ∫ t in (0 : ℝ)..1, (f ∘ F) t * (r + s * t ^ 2) := by
      simpa only [hF.zero, hF.one] using hchange.symm
    _ = ∫ t in (0 : ℝ)..1, P t := by
      apply intervalIntegral.integral_congr
      simpa only [hI] using hcomp
    _ = r * (a + b / 2 + c / 3 + d / 4) +
        s * (a / 3 + b / 4 + c / 5 + d / 6) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hprimitive t) hPint]
      norm_num [A]

#print axioms integrate_cubic

end SplineBounds
