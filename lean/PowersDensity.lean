import PowersCore
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace PowerLaw

open MeasureTheory Real Set Filter
open scoped Topology

/-- The integral of the density recovers every bounded interval mass of H. -/
def DensityFor (H g : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ g x) ∧ ∀ a b : ℝ, a < b →
    IntervalIntegrable g volume a b ∧ (∫ x in a..b, g x) = H b - H a

/-- Simon's density criterion on the positive half-line. -/
def SimonDensity (μ : Measure ℝ) : Prop :=
  ∃ f : ℝ → ℝ, (∀ x, 0 ≤ f x) ∧
    (∀ a b : ℝ, 0 < a → a < b →
      IntervalIntegrable f volume a b ∧ (∫ x in a..b, f x) = μ.real (Ioc a b)) ∧
    LC (fun t => f (exp t))

/-- There are two disjoint positive-mass intervals separated by a positive gap. -/
def Separated (H : ℝ → ℝ) : Prop :=
  ∃ a b c d : ℝ, a < b ∧ b < c ∧ c < d ∧ H a < H b ∧ H c < H d

end PowerLaw
