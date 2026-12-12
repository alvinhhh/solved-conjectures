import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.Basic

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace ParallelRates

def maximumCDF {ι : Type*} [Fintype ι] (r : ι → ℝ) (t : ℝ) : ℝ :=
  ∏ i, (1 - Real.exp (-(r i * t)))

theorem maximum_cdf {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ι → Ω → ℝ) (r : ι → ℝ)
    (hX : iIndepFun X P)
    (hCDF : ∀ (i : ι) (t : ℝ), 0 < t →
      P.real {ω | X i ω ≤ t} = 1 - Real.exp (-(r i * t)))
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | (Finset.univ.sup' Finset.univ_nonempty (fun i => X i ω)) ≤ t} =
      maximumCDF r t := by
  classical
  have hsets :
      {ω | (Finset.univ.sup' Finset.univ_nonempty (fun i => X i ω)) ≤ t} =
        ⋂ i, {ω | X i ω ≤ t} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.sup'_le_iff,
      Finset.mem_univ, forall_true_left]
  have hind :
      P (⋂ i, {ω | X i ω ≤ t}) = ∏ i, P {ω | X i ω ≤ t} :=
    hX.meas_iInter (fun i => ⟨Iic t, measurableSet_Iic, rfl⟩)
  rw [hsets]
  calc
    P.real (⋂ i, {ω | X i ω ≤ t}) = ∏ i, P.real {ω | X i ω ≤ t} := by
      simpa only [measureReal_def, ENNReal.toReal_prod] using
        congrArg ENNReal.toReal hind
    _ = maximumCDF r t := by
      unfold maximumCDF
      exact Finset.prod_congr rfl (fun i _ => hCDF i t ht)

#print axioms maximum_cdf

end ParallelRates
