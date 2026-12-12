import FosMeas
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace Fos
open MeasureTheory

/-- Exchange a continuous weighted quota integral with the expectation over voter weights. -/
theorem power_fubini (n k : ℕ) (h : ℝ → ℝ) (hh : Continuous h) :
    IntervalIntegrable (fun q => h q * power n k q) volume 0 1 ∧
    Integrable (fun y : Fin n → ℝ => ∫ q in (0 : ℝ)..1, h q * pivot k y q) (cube n) ∧
    (∫ q in (0 : ℝ)..1, h q * power n k q) =
      ∫ y, (∫ q in (0 : ℝ)..1, h q * pivot k y q) ∂cube n := by
  let ν := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let F := fun z : (Fin n → ℝ) × ℝ => h z.2 * pivot k z.1 z.2
  have ih : Integrable h ν := (hh.intervalIntegrable 0 1 (μ := volume)).1
  obtain ⟨C, _, hb⟩ := pivot_bound n
  have hm : Measurable F := (hh.measurable.comp measurable_snd).mul (pivot_measurable n k)
  have hi : Integrable F ((cube n).prod ν) := by
    refine ((ih.norm.mul_const C).comp_snd (cube n)).mono' hm.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun z => ?_
    change ‖h z.2 * pivot k z.1 z.2‖ ≤ ‖h z.2‖ * C
    rw [norm_mul, Real.norm_eq_abs (pivot k z.1 z.2)]
    exact mul_le_mul_of_nonneg_left (hb k z.1 z.2) (norm_nonneg _)
  have he : (fun q => ∫ y, F (y, q) ∂cube n) = fun q => h q * power n k q := by
    funext q
    exact integral_const_mul (μ := cube n) (h q) (fun y => pivot k y q)
  have hleft := hi.integral_prod_right
  have hswap : (∫ q, (∫ y, F (y, q) ∂cube n) ∂ν) = ∫ y, (∫ q, F (y, q) ∂ν) ∂cube n :=
    (integral_prod_symm F hi).symm.trans (integral_prod F hi)
  rw [he] at hleft hswap
  simp only [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  exact ⟨hleft, hi.integral_prod_left, hswap⟩

end Fos

#print axioms Fos.power_fubini
