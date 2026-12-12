import FosAnswer
import FosDensity

/-! The lower-median example with its distribution hypotheses. -/

namespace Fos
open MeasureTheory Filter
noncomputable section

/-- The law before normalization by the sum of the sampled weights. -/
def rawLaw : Measure ℝ := (volume.restrict (Set.Icc (0 : ℝ) 1)).map raw

theorem positive_lower_endpoint :
    0 < sSup {t : ℝ | rawLaw (Set.Iio t) = 0} := by
  let _ : IsProbabilityMeasure rawLaw := raw_probability
  have hs : ∀ᵐ x ∂rawLaw, 1 ≤ x ∧ x ≤ 1 + eps := raw_support
  have hb : BddAbove {t : ℝ | rawLaw (Set.Iio t) = 0} := by
    refine ⟨1 + eps, ?_⟩
    intro t ht
    have ht' := measure_eq_zero_iff_ae_notMem.mp (show rawLaw (Set.Iio t) = 0 from ht)
    obtain ⟨x, hx, hxt⟩ := (hs.and ht').exists
    exact (le_of_not_gt (show ¬ x < t from hxt)).trans hx.2
  have h1 : rawLaw (Set.Iio 1) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hs] with x hx
    exact not_lt.mpr hx.1
  exact lt_of_lt_of_le zero_lt_one (le_csSup hb h1)

theorem nonconstant_law (c : ℝ) : ¬ ∀ᵐ x ∂rawLaw, x = c := by
  let _ : IsProbabilityMeasure rawLaw := raw_probability
  let _ : NullSingletonClass rawLaw := raw_null_singletons
  intro hc
  obtain ⟨x,he,hn⟩ := (hc.and (rawLaw.ae_ne c)).exists
  exact hn he

/-- The same raw law works in every interior interval, with a single quota
chosen in that interval for the entire sequence of even electorate sizes. -/
theorem median_failure {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    IsProbabilityMeasure rawLaw ∧
    (∀ᵐ x ∂rawLaw, 0 < x) ∧
    (∀ c : ℝ, ¬ ∀ᵐ x ∂rawLaw, x = c) ∧
    rawLaw = volume.withDensity (fun x => ENNReal.ofReal (rawPDF x)) ∧
    (∀ x : ℝ, 0 ≤ rawPDF x ∧ rawPDF x ≤ 4096 * (1/2 : ℝ)^x) ∧
    0 < sSup {t : ℝ | rawLaw (Set.Iio t) = 0} ∧
    ∃ q ∈ Set.Ioo a b,
      (¬ Tendsto (fun k : ℕ => ((2*k:ℕ):ℝ)^2 * error k q) atTop (nhds 0)) ∧
      ¬ ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ r < 1 ∧
        ∀ᶠ k : ℕ in atTop, |error k q| ≤ C * r^(2*k) := by
  exact ⟨raw_probability, raw_support.mono (fun _ h => zero_lt_one.trans_le h.1),
    nonconstant_law, raw_density, raw_envelope, positive_lower_endpoint, counterexample ha hab hb⟩

end
end Fos

#print axioms Fos.positive_lower_endpoint
#print axioms Fos.nonconstant_law
#print axioms Fos.median_failure
#print axioms Fos.rawLaw
