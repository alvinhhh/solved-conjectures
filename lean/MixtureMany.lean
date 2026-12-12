import MixtureModel

set_option autoImplicit false
noncomputable section

namespace DisjointMixture
open MeasureTheory Set

variable {ι : Type*} [Fintype ι]

def many (μ : ι → Measure ℝ) (w : ι → ℝ) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (w i) • μ i

theorem many_prob (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    IsProbabilityMeasure (many μ w) := by
  constructor
  change (∑ i, ENNReal.ofReal (w i) • μ i) univ = 1
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), hs]
  simp

theorem many_S (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (x : ℝ) :
    S (many μ w) x = ∑ i, w i * S (μ i) x := by
  have hfin (i : ι) : (ENNReal.ofReal (w i) • μ i) (Ioi x) ≠ ⊤ := by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  unfold S many Measure.real
  rw [Measure.finsetSum_apply, ENNReal.toReal_sum (fun i _ => hfin i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hw i)]

theorem many_integrable (μ : ι → Measure ℝ) (w : ι → ℝ)
    (hi : ∀ i, Integrable (fun u : ℝ => u) (μ i)) :
    Integrable (fun u : ℝ => u) (many μ w) := by
  unfold many
  exact integrable_finsetSum_measure.mpr fun i _ =>
    (hi i).smul_measure ENNReal.ofReal_ne_top

theorem many_T (μ : ι → Measure ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hi : ∀ i, Integrable (fun u : ℝ => u) (μ i)) (x : ℝ) :
    T (many μ w) x = ∑ i, w i * T (μ i) x := by
  unfold T many
  rw [← Measure.sum_fintype, Measure.restrict_sum _ measurableSet_Ioi,
    Measure.sum_fintype]
  simp only [Measure.restrict_smul]
  rw [integral_finsetSum_measure (fun i _ =>
    (hi i).restrict.smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [ENNReal.toReal_ofReal (hw i)]

#print axioms many_prob
#print axioms many_S
#print axioms many_integrable
#print axioms many_T

end DisjointMixture
