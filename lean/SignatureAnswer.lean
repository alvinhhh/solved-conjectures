import SignatureLaw
import SignatureFormula
import SignatureRatios

/-! The three signature assertions, tested on six independent continuous lifetimes. -/

open MeasureTheory
namespace LifeSignature

/-- The support conditions on page 170 allow failures of (9), (10) and
Theorem 2.1(c)(i), respectively. Each denominator in the two ratio comparisons
is strictly positive. The last witness violates the score condition on every
interval starting at zero. -/
theorem signature_counterexamples (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    (∃ w : System, coherent w = true ∧
      HasSupport (signature μ w) 1 3 ∧
      0 < tail (signature μ w) 2 ∧ 0 < tail (signature μ w) 3 ∧
      forwardRatio (signature μ w) 3 < forwardRatio (signature μ w) 2) ∧
    (∃ w : System, coherent w = true ∧
      HasSupport (signature μ w) 4 6 ∧
      0 < initial (signature μ w) 4 ∧ 0 < initial (signature μ w) 5 ∧
      reverseRatio (signature μ w) 4 < reverseRatio (signature μ w) 5) ∧
    (∃ w : System, coherent w = true ∧
      HasSupport (signature μ w) 3 4 ∧
      ∀ v : ℝ, 0 < v → ¬ AntitoneOn (hazardScore (signature μ w)) (Set.Ioo 0 v)) := by
  have law (w : System) (hw : coherent w = true) :
      ∀ i, 1 ≤ i → i ≤ 6 → signature μ w i = (mass w i : ℝ) / 720 :=
    fun _ _ hi => signature_eq μ hw hi
  exact ⟨⟨prefixSys, prefix_data.1, prefix_violation _ (law _ prefix_data.1)⟩,
    ⟨dual prefixSys, suffix_data.1, suffix_violation _ (law _ suffix_data.1)⟩,
    ⟨middleSys, middle_data.1, middle_support _ (law _ middle_data.1),
      fails_middle _ (law _ middle_data.1)⟩⟩

#print axioms signature_counterexamples

end LifeSignature
