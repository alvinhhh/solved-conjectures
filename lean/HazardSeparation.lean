import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Filter

namespace HazardSeparation

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {c : ℝ}

/-- Take μ to be the measure restricted to a single prefix. A common nonnegative
separator transfers the integral comparison to the weighted hazard powers. -/
theorem integral_mul_le_of_separation {wX wY BX BY : α → ℝ}
    (hwX : Integrable wX μ) (hwY : Integrable wY μ)
    (hX : Integrable (fun x => BX x * wX x) μ)
    (hY : Integrable (fun x => BY x * wY x) μ)
    (hnX : ∀ᵐ x ∂μ, 0 ≤ wX x) (hnY : ∀ᵐ x ∂μ, 0 ≤ wY x)
    (hc : 0 ≤ c) (hbX : ∀ᵐ x ∂μ, c ≤ BX x) (hbY : ∀ᵐ x ∂μ, BY x ≤ c)
    (h : (∫ x, wY x ∂μ) ≤ ∫ x, wX x ∂μ) :
    (∫ x, BY x * wY x ∂μ) ≤ ∫ x, BX x * wX x ∂μ := by
  calc
    (∫ x, BY x * wY x ∂μ) ≤ ∫ x, c * wY x ∂μ := by
      apply integral_mono_ae hY (hwY.const_mul c)
      filter_upwards [hbY, hnY] with x hb hn
      exact mul_le_mul_of_nonneg_right hb hn
    _ = c * (∫ x, wY x ∂μ) := integral_const_mul c wY
    _ ≤ c * (∫ x, wX x ∂μ) := mul_le_mul_of_nonneg_left h hc
    _ = ∫ x, c * wX x ∂μ := (integral_const_mul c wX).symm
    _ ≤ ∫ x, BX x * wX x ∂μ := by
      apply integral_mono_ae (hwX.const_mul c) hX
      filter_upwards [hbX, hnX] with x hb hn
      exact mul_le_mul_of_nonneg_right hb hn

/-- A single factor on both sides of the separator must be constant a.e. -/
theorem ae_eq_const_of_separation {B : α → ℝ}
    (hlo : ∀ᵐ x ∂μ, c ≤ B x) (hhi : ∀ᵐ x ∂μ, B x ≤ c) :
    B =ᵐ[μ] (fun _ => c) := by
  filter_upwards [hlo, hhi] with x hl hh
  exact le_antisymm hh hl

end HazardSeparation
