import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory InformationTheory
open scoped ENNReal

namespace HermiteDeficit

/-- The tangent to the KL integrand at exp (-τ * p), including the endpoint r = 0. -/
lemma klFun_tangent (τ p r : ℝ) (hr : 0 ≤ r) :
    τ * (p - r * p) - (Real.exp (-τ * p) - 1 + τ * p) ≤ klFun r := by
  rcases hr.eq_or_lt with h | h
  · rw [← h, klFun_zero]
    linarith only [Real.exp_pos (-τ * p)]
  have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-τ * p - Real.log r)) hr
  rw [Real.exp_sub, Real.exp_log h, div_mul_cancel₀ _ h.ne'] at ht
  rw [klFun_apply]
  linarith only [ht]


/-- An expectation gap and an exponential remainder bound imply a quadratic KL bound. -/
theorem entropy_bound {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (P : α → ℝ) (τ : ℝ)
    (_hP : Measurable P) (hμ : Integrable P μ) (hν : Integrable P ν)
    (hexp : Integrable (fun x ↦ Real.exp (-τ * P x)) ν)
    (hgap : (∫ x, P x ∂ν) - (∫ x, P x ∂μ) = τ)
    (hrem : (∫ x, Real.exp (-τ * P x) - 1 + τ * P x ∂ν) ≤ τ ^ 2 / 2) :
    ENNReal.ofReal (τ ^ 2 / 2) ≤ InformationTheory.klDiv μ ν := by
  by_cases htop : klDiv μ ν = ∞
  · rw [htop]
    exact le_top
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.mp htop
  rw [klDiv_of_ac_of_integrable hac hllr, ← integral_klFun_rnDeriv hac hllr]
  apply ENNReal.ofReal_le_ofReal
  have hd : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * P x) ν :=
    (integrable_toReal_rnDeriv_mul_iff hac).mpr hμ
  have htest : Integrable (fun x ↦ τ * (P x - (μ.rnDeriv ν x).toReal * P x)) ν :=
    (hν.sub hd).const_mul τ
  have hrest : Integrable (fun x ↦ Real.exp (-τ * P x) - 1 + τ * P x) ν :=
    (hexp.sub (integrable_const (1 : ℝ))).add (hν.const_mul τ)
  calc
    τ ^ 2 / 2 ≤ ∫ x, τ * (P x - (μ.rnDeriv ν x).toReal * P x) -
        (Real.exp (-τ * P x) - 1 + τ * P x) ∂ν := by
      rw [integral_sub htest hrest, integral_const_mul, integral_sub hν hd,
        integral_toReal_rnDeriv_mul hac, hgap]
      linarith only [hrem]
    _ ≤ ∫ x, klFun (μ.rnDeriv ν x).toReal ∂ν := by
      refine integral_mono (htest.sub hrest) ((integrable_klFun_rnDeriv_iff hac).mpr hllr) ?_
      exact fun x ↦ klFun_tangent τ (P x) _ ENNReal.toReal_nonneg


end HermiteDeficit
