import PowersBlendExist
import PowersBlendScale
import PowersBlendMix
import PowersBlendRoot
import PowersSimon

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace PowerLaw

open Real MeasureTheory ProbabilityTheory

/-- With no restriction on the mode, the product definition does not
imply power unimodality. Even an arbitrary independent multiplier works. -/
theorem unrestricted_product :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, 0 < x) ∧
      (∀ ν : Measure ℝ, IsProbabilityMeasure ν → Unimodal (independentProduct μ ν)) ∧
      ProductMSU μ ∧ ¬ Unimodal (μ.map (fun x : ℝ => x ^ (1/2 : ℝ))) := by
  obtain ⟨μ, hμ, h⟩ := blend_exists
  have all (ν : Measure ℝ) [IsProbabilityMeasure ν] : Unimodal (independentProduct μ ν) :=
    product_mode μ ν (blend_scale μ h)
  exact ⟨μ, hμ, h.1, fun ν _ => all ν, fun ν _ _ => all ν, blend_root μ h⟩

end PowerLaw
