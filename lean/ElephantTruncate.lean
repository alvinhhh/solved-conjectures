import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

open MeasureTheory Set Real Filter
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Elephant.GammaLaw

/-- A second moment bound makes the truncation error uniform along a weak limit. -/
theorem transfer {P : ℕ → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}
    (hQ : Tendsto P atTop (𝓝 Q)) {f : ℝ → ℝ} (hc : Continuous f)
    (hn : ∀ x, 0 ≤ f x) {A B : ℝ}
    (hi : ∀ n, Integrable f (P n : Measure ℝ))
    (hj : ∀ n, Integrable (fun x => f x ^ 2) (P n : Measure ℝ))
    (ha : Tendsto (fun n => ∫ x, f x ∂(P n : Measure ℝ)) atTop (𝓝 A))
    (hb : Tendsto (fun n => ∫ x, f x ^ 2 ∂(P n : Measure ℝ)) atTop (𝓝 B)) :
    Integrable f (Q : Measure ℝ) ∧ (∫ x, f x ∂(Q : Measure ℝ)) = A := by
  let r := fun k : ℕ => (k : ℝ) + 1
  have hr (k : ℕ) : 0 < r k := by unfold r; positivity
  let g : ℕ → ℝ →ᵇ ℝ := fun k => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => min (f x) (r k)) (hc.min continuous_const) (r k)
    (fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hn x) (hr k).le)]
                 exact min_le_right _ _)
  have gn (k : ℕ) (x : ℝ) : 0 ≤ g k x := le_min (hn x) (hr k).le
  have hg (k : ℕ) := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ (g k)
  let I := fun k => ∫ x, g k x ∂(Q : Measure ℝ)
  have hu (k : ℕ) : I k ≤ A := le_of_tendsto_of_tendsto (hg k) ha
    (Eventually.of_forall fun n => integral_mono ((g k).integrable _) (hi n)
      (fun x => min_le_left _ _))
  have hl (k : ℕ) : A - B / r k ≤ I k := by
    apply sub_le_iff_le_add.mpr
    apply le_of_tendsto_of_tendsto ha ((hg k).add (hb.div_const (r k)))
    filter_upwards with n
    rw [← integral_div, ← integral_add ((g k).integrable _) ((hj n).div_const _)]
    apply integral_mono (hi n) (((g k).integrable _).add ((hj n).div_const _))
    intro x
    change f x ≤ min (f x) (r k) + f x ^ 2 / r k
    rcases le_total (f x) (r k) with hx|hx
    · rw [min_eq_left hx]
      exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (hr k).le)
    · rw [min_eq_right hx]
      exact (le_div_iff₀ (hr k) |>.mpr (by nlinarith [mul_le_mul_of_nonneg_left hx (hn x)]) :
        f x ≤ f x ^ 2 / r k).trans (le_add_of_nonneg_left (hr k).le)
  have rt : Tendsto r atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hI : Tendsto I atTop (𝓝 A) := by
    have ht : Tendsto (fun k => A - B / r k) atTop (𝓝 A) := by
      simpa using (tendsto_const_nhds (x := A)).sub
        ((tendsto_const_nhds (x := B)).div_atTop rt)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds hl hu
  have ha0 : 0 ≤ A := (integral_nonneg (gn 0) : 0 ≤ I 0).trans (hu 0)
  have hlim : Tendsto (fun k => ∫⁻ x, ENNReal.ofReal (g k x) ∂(Q : Measure ℝ))
      atTop (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂(Q : Measure ℝ))) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · exact fun k => (g k).continuous.measurable.ennreal_ofReal.aemeasurable
    · filter_upwards with x i j hij
      apply ENNReal.ofReal_le_ofReal
      exact min_le_min le_rfl (add_le_add (Nat.cast_le.mpr hij) le_rfl)
    · filter_upwards with x
      apply tendsto_const_nhds.congr'
      filter_upwards [rt.eventually (eventually_ge_atTop (f x))] with k hk
      exact congrArg ENNReal.ofReal (min_eq_left hk).symm
  have he : (∫⁻ x, ENNReal.ofReal (f x) ∂(Q : Measure ℝ)) = ENNReal.ofReal A := by
    refine tendsto_nhds_unique hlim ((ENNReal.tendsto_ofReal hI).congr ?_)
    exact fun k => ofReal_integral_eq_lintegral_ofReal ((g k).integrable _) (ae_of_all _ (gn k))
  constructor
  · refine ⟨hc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_eq_abs, abs_of_nonneg (hn _), he, ENNReal.ofReal_lt_top]
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hc.aestronglyMeasurable,
      he, ENNReal.toReal_ofReal ha0]

end Elephant.GammaLaw
