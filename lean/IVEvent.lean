import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace Inverse

/-- Probability curves of increasing Boolean events, by conditioning on one bit. -/
inductive Event : (ℝ → ℝ) → Prop
  | zero : Event (fun _ => 0)
  | one : Event (fun _ => 1)
  | split {a b : ℝ → ℝ} : Event a → Event b →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, a t ≤ b t) →
      Event (fun t => (1-t) * a t + t * b t)

def low (t x : ℝ) : ℝ :=
  min (2 * (1-t) * x) (min (t^2 + (1-2*t)*x) (t*(1-x)))

def first (q : ℝ → ℝ) : ℝ := ∫ t in (0:ℝ)..1, t * q t
def second (q : ℝ → ℝ) : ℝ := ∫ t in (0:ℝ)..1, (1-t) * q t

def Cross (q h : ℝ → ℝ) (z : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ (t-z) * (q t - h t)

end Inverse

#print axioms Inverse.Event
#print axioms Inverse.low
#print axioms Inverse.first
#print axioms Inverse.second
#print axioms Inverse.Cross
