import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

open MeasureTheory Set Real Filter
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Elephant.GammaLaw

/-- Bilateral exponential control yields a weakly convergent subsequence. -/
theorem select_limit (P : ℕ → ProbabilityMeasure ℝ) (B : ℝ)
    (hi : ∀ n, Integrable (fun x => exp x + exp (-x)) (P n : Measure ℝ))
    (hb : ∀ n, (∫ x, exp x + exp (-x) ∂(P n : Measure ℝ)) ≤ B) :
    ∃ Q : ProbabilityMeasure ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (P ∘ φ) atTop (𝓝 Q) := by
  have hc : IsCompact (closure (range P)) := by
    apply isCompact_closure_of_isTightMeasureSet
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases htop : ε = ∞
    · exact ⟨∅, isCompact_empty, fun μ _ => htop.symm ▸ le_top⟩
    have hp := ENNReal.toReal_pos hε.ne' htop
    let R := max 1 (B / ε.toReal)
    have hr : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨Icc (-R) R, isCompact_Icc, ?_⟩
    rintro μ ⟨ν, ⟨n, rfl⟩, rfl⟩
    let f := fun x : ℝ => exp x + exp (-x)
    have hsub : (Icc (-R) R)ᶜ ⊆ {x | R ≤ f x} := by
      intro x hx
      change R ≤ exp x + exp (-x)
      simp only [mem_compl_iff, mem_Icc, not_and] at hx
      by_cases h : -R ≤ x
      · linarith [hx h, add_one_le_exp x, exp_pos (-x)]
      · linarith [add_one_le_exp (-x), exp_pos x]
    refine (measure_mono hsub).trans ?_
    rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) htop]
    apply le_of_mul_le_mul_left _ hr
    have hbound : B ≤ R * ε.toReal := (div_le_iff₀ hp).mp (le_max_right _ _)
    exact (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun x => add_nonneg (exp_pos x).le (exp_pos (-x)).le) (hi n) R).trans
      ((hb n).trans hbound)
  obtain ⟨Q, _, φ, hφ, hQ⟩ := hc.tendsto_subseq (fun n => subset_closure (mem_range_self (f := P) n))
  exact ⟨Q, φ, hφ, hQ⟩
