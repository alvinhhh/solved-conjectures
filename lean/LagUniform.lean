import LagDensity
import LagPolynomial
import LagGamma

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal

namespace LagCounter

theorem segment_log_integrable {s : ℝ} (hs : 0 < s) :
    Integrable (llr segmentLaw (gammaMeasure s 1)) segmentLaw := by
  apply Integrable.congr _ (density_ratio hs).2.symm
  let I := Icc (1/2 : ℝ) (3/2 : ℝ)
  have hx0 : ∀ x ∈ I, 0 < x :=
    fun _ hx => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hx.1
  have hg : ContinuousOn (gammaPDFReal s 1) I := by
    have hpow : ContinuousOn (fun x : ℝ => x ^ (s-1)) I :=
      continuousOn_id.rpow_const fun x hx => Or.inl (hx0 x hx).ne'
    have h₁ : ContinuousOn
        (fun x : ℝ => 1 ^ s / Real.Gamma s * x ^ (s-1) * Real.exp (-(1*x))) I :=
      (continuousOn_const.mul hpow).mul (continuousOn_const.mul continuousOn_id).neg.rexp
    exact h₁.congr fun x hx => by
      simp only [gammaPDFReal, ite_eq_left (hx0 x hx).le]
  have hp : ∀ x ∈ I, gammaPDFReal s 1 x ≠ 0 :=
    fun x hx => (gammaPDFReal_pos hs zero_lt_one (hx0 x hx)).ne'
  have hc : ContinuousOn (fun x => Real.log (1 / gammaPDFReal s 1 x)) I :=
    (continuousOn_const.div hg hp).log fun x hx => div_ne_zero one_ne_zero (hp x hx)
  exact hc.integrableOn_compact isCompact_Icc

theorem laguerre_counterexample :
    ∃ (α : ℝ) (μ : Measure ℝ), -1 < α ∧ IsProbabilityMeasure μ ∧
      μ (Ioi 0) = 1 ∧ Integrable (lagTwo (α + 1)) μ ∧
      (∫ x, lagTwo (α + 1) x ∂μ) < 0 ∧
      klDiv μ (gammaMeasure (α + 1) 1) <
        ENNReal.ofReal ((∫ x, lagTwo (α + 1) x ∂μ) ^ 2 / 2) := by
  refine ⟨-99/100, segmentLaw, by norm_num, segment_probability, ?_⟩
  rw [show (-99/100 : ℝ) + 1 = 1/100 by norm_num]
  have hprob := segment_probability
  have hs : (0 : ℝ) < 1/100 := by norm_num
  have hgp := isProbabilityMeasure_gammaMeasure hs zero_lt_one
  have hin : ∀ᵐ x ∂segmentLaw, x ∈ Icc (1/2 : ℝ) (3/2 : ℝ) :=
    ae_restrict_mem measurableSet_Icc
  have hpos : segmentLaw (Ioi 0) = 1 := by
    apply (mem_ae_iff_prob_eq_one measurableSet_Ioi).mp
    filter_upwards [hin] with x hx
    exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hx.1
  have hi : Integrable (lagTwo (1/100)) segmentLaw :=
    (lagTwo_continuous _).continuousOn.integrableOn_compact isCompact_Icc
  have hE : (∫ x, lagTwo (1/100) x ∂segmentLaw) ≤ -4 := by
    have he := integral_mono_ae hi (integrable_const (-4 : ℝ))
      (hin.mono fun _ hx => lagTwo_le hx)
    simpa using he
  refine ⟨hpos, hi, by linarith, ?_⟩
  obtain ⟨hac, hllr⟩ := density_ratio hs
  have hj := segment_log_integrable hs
  have hD : (∫ x, llr segmentLaw (gammaMeasure (1/100) 1) x ∂segmentLaw) ≤ 7 := by
    have he := integral_mono_ae hj (integrable_const (7 : ℝ))
      ((hllr.and hin).mono fun x hx => hx.1.le.trans (logGammaBound hx.2))
    simpa using he
  rw [klDiv_of_ac_of_integrable hac hj, probReal_univ, probReal_univ, add_sub_cancel_right]
  have hl : (8 : ℝ) ≤ (∫ x, lagTwo (1/100) x ∂segmentLaw) ^ 2 / 2 := by
    nlinarith [sq_nonneg ((∫ x, lagTwo (1/100) x ∂segmentLaw) + 4)]
  apply (ENNReal.ofReal_lt_ofReal_iff (lt_of_lt_of_le (by norm_num : (0:ℝ) < 8) hl)).mpr
  exact lt_of_le_of_lt hD (lt_of_lt_of_le (by norm_num : (7:ℝ) < 8) hl)

end LagCounter
