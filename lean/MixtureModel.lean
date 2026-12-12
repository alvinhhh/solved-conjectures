import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.ConditionalProbability

/-! A probability law is tested at each positive age with positive
survival probability. The odds parameter t gives the lower component
probability t/(1+t), so t>0 covers all interior mixing probabilities. -/
set_option autoImplicit false
noncomputable section
namespace DisjointMixture
open MeasureTheory Set

def S (ν : Measure ℝ) (x : ℝ) : ℝ := ν.real (Ioi x)
def T (ν : Measure ℝ) (x : ℝ) : ℝ := ∫ u in Ioi x, u ∂ν
def average (ν : Measure ℝ) : ℝ := ∫ u, u ∂ν

def residual (ν : Measure ℝ) (x : ℝ) : ℝ :=
  ((∫ u in Ioi x, u - x ∂ν) / S ν x) / x

def ages (ν : Measure ℝ) : Set ℝ := {x | 0 < x ∧ 0 < S ν x}
def DGMRL (ν : Measure ℝ) : Prop := AntitoneOn (residual ν) (ages ν)

def mixture (ν η : Measure ℝ) (t : ℝ) : Measure ℝ :=
  ENNReal.ofReal (t/(1+t)) • ν + ENNReal.ofReal (1/(1+t)) • η

structure Split (ν η : Measure ℝ) (b : ℝ) : Prop where
  pos : 0 < b
  lower : ∀ᵐ u ∂ν, u ∈ Icc 0 b
  upper : ∀ᵐ u ∂η, b < u
  finite : Integrable (fun u : ℝ => u) η
  decreasing : DGMRL η

def scale (ν : Measure ℝ) (t x : ℝ) : ℝ := x*(1+t*S ν x)

def score (ν : Measure ℝ) (μ t x : ℝ) : ℝ := (μ+t*T ν x) / scale ν t x

def Preserves (ν : Measure ℝ) (b μ t : ℝ) : Prop :=
  AntitoneOn (score ν μ t) (Ioc 0 b)

def MeanTest (ν : Measure ℝ) (b μ t : ℝ) : Prop :=
  ∀ x y : ℝ, 0 < x → x < y → y ≤ b → scale ν t y < scale ν t x →
    μ ≤ t * (scale ν t y * T ν x - scale ν t x * T ν y) /
      (scale ν t x - scale ν t y)

def Bounded (ν : Measure ℝ) (b : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : ℝ, 0 < x → x < y → y ≤ b →
    x * ν.real (Ioc x y) ≤ K * (y-x)

def Chords (ν : Measure ℝ) (b : ℝ) : Prop :=
  ∀ x y : ℝ, 0 < x → x < y → y ≤ b →
    (b-y)*ν.real (Ioc x y) ≤ (y-x)*S ν y

def Cutoff (ν : Measure ℝ) (b μ t : ℝ) : Prop :=
  ∀ x y : ℝ, 0 < x → x < y → y ≤ b →
    t*b*(μ-b)*ν.real (Ioc x y) ≤ μ*(y-x)

end DisjointMixture
