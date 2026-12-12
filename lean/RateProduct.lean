import RateIndependence
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Exponential

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace ParallelRates

def productCDF {ι : Type*} [Fintype ι] [Nonempty ι] (r : ι → ℝ) (t : ℝ) : ℝ :=
  (Measure.pi (fun i => expMeasure (r i))).real
    {ω : ι → ℝ | (Finset.univ.sup' Finset.univ_nonempty (fun i => ω i)) ≤ t}

theorem product_probability {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    IsProbabilityMeasure (Measure.pi (fun i => expMeasure (r i))) := by
  let : ∀ i : ι, IsProbabilityMeasure (expMeasure (r i)) :=
    fun i => isProbabilityMeasure_expMeasure (hr i)
  infer_instance

theorem product_cdf {ι : Type*} [Fintype ι] [Nonempty ι]
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) {t : ℝ} (ht : 0 < t) :
    productCDF r t = maximumCDF r t := by
  classical
  let : ∀ i : ι, IsProbabilityMeasure (expMeasure (r i)) :=
    fun i => isProbabilityMeasure_expMeasure (hr i)
  have hsets :
      {ω : ι → ℝ | (Finset.univ.sup' Finset.univ_nonempty (fun i => ω i)) ≤ t} =
        Set.pi Set.univ (fun _ : ι => Iic t) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Iic,
      Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]
  have hrectangle :
      (Measure.pi (fun i => expMeasure (r i)))
          {ω : ι → ℝ | (Finset.univ.sup' Finset.univ_nonempty (fun i => ω i)) ≤ t} =
        ∏ i, expMeasure (r i) (Iic t) := by
    rw [hsets]
    exact Measure.pi_pi _ _
  calc
    productCDF r t = ∏ i, (expMeasure (r i)).real (Iic t) := by
      simpa only [productCDF, measureReal_def, ENNReal.toReal_prod] using
        congrArg ENNReal.toReal hrectangle
    _ = maximumCDF r t := by
      unfold maximumCDF
      apply Finset.prod_congr rfl
      intro i _
      rw [← cdf_eq_real, cdf_expMeasure_eq (hr i), ite_eq_left ht.le]

#print axioms product_probability
#print axioms product_cdf

end ParallelRates
