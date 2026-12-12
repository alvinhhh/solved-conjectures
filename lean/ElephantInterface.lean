import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

open MeasureTheory ProbabilityTheory
noncomputable section
namespace ElephantMoment

def normalEven (n : ℕ) : ℝ :=
  ((2*n).factorial : ℝ) / (2^n * (n.factorial : ℝ))

/-- The interpolation and the Laplace transform restricted to even arguments.
Finiteness of the Laplace integrals excludes the default value of a divergent
Bochner integral. Finiteness of the W moments will follow. -/
structure Inputs (W Y : Measure ℝ) (a ρ : ℝ) (D : ℝ → ℝ) : Prop where
  a_pos : 0 < a
  rho_pos : 0 < ρ
  interp : ∀ n : ℕ, D ↑(2*n) =
    (Real.Gamma (1 + a * ↑(2*n)) / ((2*n).factorial : ℝ) *
      (∫ w, w^(2*n) ∂W)) / ρ^(2*n)
  finite : ∀ n : ℕ, Integrable (fun y : ℝ => Real.exp (-(↑(2*n) : ℝ) * y)) Y
  laplace : ∀ n : ℕ, (∫ y, Real.exp (-(↑(2*n) : ℝ) * y) ∂Y) =
    Real.Gamma (1 + a * ↑(2*n)) / (Real.Gamma (1 + (↑(2*n) : ℝ)/2) * D ↑(2*n))

def signLaw : Measure ℝ :=
  (2 : ENNReal)⁻¹ • Measure.dirac 1 + (2 : ENNReal)⁻¹ • Measure.dirac (-1)

def amplitude (ρ y : ℝ) : ℝ := Real.exp (-y) / (ρ * Real.sqrt 2)

def xiLaw (Y : Measure ℝ) (ρ : ℝ) : Measure ℝ :=
  (signLaw.prod Y).map (fun z => z.1 * amplitude ρ z.2)

def productLaw (U V : Measure ℝ) : Measure ℝ :=
  (U.prod V).map (fun z => z.1 * z.2)

end ElephantMoment
