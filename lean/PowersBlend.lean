import PowersAnswer
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace PowerLaw

open Real MeasureTheory ProbabilityTheory Set

/-- The distribution function of an equal mixture of the uniform laws on
(0,1) and (0,2). -/
def blend (t : ℝ) : ℝ :=
  (max 0 (min 1 t) + max 0 (min 1 (t / 2))) / 2

def TwoUniforms (μ : Measure ℝ) : Prop :=
  (∀ᵐ x ∂μ, 0 < x) ∧ (∀ t : ℝ, μ.real (Iic t) = blend t) ∧
    (∀ t : ℝ, μ.real (Ici t) = 1 - blend t)

/-- Law of X times an independent variable of law ν. -/
def independentProduct (μ ν : Measure ℝ) : Measure ℝ :=
  (μ.prod ν).map (fun p => p.1 * p.2)

def ProductMSU (μ : Measure ℝ) : Prop :=
  ∀ ν : Measure ℝ, IsProbabilityMeasure ν → Unimodal ν → Unimodal (independentProduct μ ν)

end PowerLaw
