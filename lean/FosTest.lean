import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Smoothly weighted tests of the pivot probability, localized in quota. -/

namespace Fos
open MeasureTheory

/-- Unit mass, two integrated derivative identities and uniform Taylor bounds. -/
structure QuotaTest (h d e : ℝ → ℝ) (C : ℝ) : Prop where
  pos : 0 < C
  continuous : Continuous h
  first : Continuous d
  second : Continuous e
  nonneg : ∀ x, 0 ≤ h x
  norm : (∫ x in (0:ℝ)..1, h x) = 1
  linear : (∫ x in (0:ℝ)..1, (1/2-x) * d x) = 1
  quadratic : (∫ x in (0:ℝ)..1, x * (1-x) * e x / 2) = -1
  bound : ∀ x ∈ Set.Icc (0:ℝ) 1, |e x| ≤ C
  first_order : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
    |h y - (h x + d x * (y-x))| ≤ C * (y-x)^2
  second_order : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
    |h y - (h x + d x * (y-x) + e x / 2 * (y-x)^2)| ≤ C * |y-x|^3

end Fos

#print axioms Fos.QuotaTest
