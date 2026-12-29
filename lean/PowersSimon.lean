import PowersBound
import PowersSubstitution
import PowersFTC
import PowersTiltTurn
import PowersZero
import PowersSeparate
import PowersLimit
import PowersRight
import PowersMeasure
import PowersMeasureBack

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace PowerLaw

open Real MeasureTheory ProbabilityTheory

/-- A version of the Lebesgue density for which the log-concavity condition
holds pointwise. Its values off the positive axis are fixed to zero. -/
def MSUStar (μ : Measure ℝ) : Prop :=
  ∃ f : ℝ → ℝ, (∀ x, 0 ≤ f x) ∧ (∀ x, x ≤ 0 → f x = 0) ∧
    AEMeasurable f volume ∧ μ = volume.withDensity (fun x => ENNReal.ofReal (f x)) ∧
    LC (fun t => f (exp t))

theorem simon_powers (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hp : ∀ᵐ x ∂μ, 0 < x) (hn : ¬ ∃ c : ℝ, ∀ᵐ x ∂μ, x = c) :
    (∀ r : ℝ, Unimodal (μ.map (fun x : ℝ => x^r))) ↔ MSUStar μ := by
  constructor
  · intro h
    have hlog := (window_law _).mpr ((all_powers_iff μ hp).mp (fun r _ => h r))
    have bound := linear_windows (monotone_cdf _) (cdf_nonneg _) (cdf_le_one _)
      (separated_log μ hp hn) hlog
    obtain ⟨g, lim⟩ := right_limits (monotone_cdf _) bound
      ((real_power μ hp one_ne_zero).mp (h 1))
    apply measure_of_simon μ hp
    exact (simon_iff μ hp).mpr
      ⟨g, density_of_right (monotone_cdf _) bound lim, logconcave_limit hlog lim⟩
  · rintro ⟨f, hpos, -, hm, he, hc⟩ r
    obtain ⟨g, hd, hl⟩ := (simon_iff μ hp).mp (simon_of_measure μ f hpos hm he hc)
    by_cases hr : r = 0
    · subst r
      exact zero_power μ
    exact (real_power μ hp hr).mpr (mode_of_turn (strict_axis hr) (continuous_axis r)
      (monotone_cdf _) (cdf _).right_continuous (turn_of_density hd hl hr))

theorem simon_rational (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hp : ∀ᵐ x ∂μ, 0 < x) (hn : ¬ ∃ c : ℝ, ∀ᵐ x ∂μ, x = c) :
    (∀ r : ℚ, Unimodal (μ.map (fun x : ℝ => x^(r:ℝ)))) ↔ MSUStar μ := by
  rw [← simon_powers μ hp hn]
  refine ⟨fun h r => ?_, fun h r => h r⟩
  by_cases hr : r = 0
  · subst r
    exact zero_power μ
  exact (rational_suffices μ hp).mp (fun q _ => h q) r hr

end PowerLaw
