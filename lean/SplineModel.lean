import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.Fin.VecNotation

/-! A single open cubic element on [0,1]. Its functions are polynomials
of degree at most three in the reference coordinate. Integral and uniform
norm always refer to the physical interval, with density one. -/
noncomputable section
set_option autoImplicit false
namespace SplineBounds
open Set MeasureTheory

abbrev I : Set ℝ := Icc 0 1
abbrev Four := Fin 4 → ℝ

def poly (a b c d t : ℝ) : ℝ := a + b*t + c*t^2 + d*t^3

def Cubic (p : ℝ → ℝ) : Prop :=
  ∃ a b c d : ℝ, ∀ t ∈ I, p t = poly a b c d t

def Space (F f : ℝ → ℝ) : Prop := Cubic (f ∘ F)

structure Geometry (F : ℝ → ℝ) : Prop where
  cubic : Cubic F
  zero : F 0 = 0
  one : F 1 = 1
  mono : StrictMonoOn F I
  onto : SurjOn F I I
  regular : ∀ t ∈ I, ∃ v : ℝ, 0 < v ∧ HasDerivAt F v t

def lift (F p : ℝ → ℝ) (x : ℝ) : ℝ := p (Function.invFunOn F I x)

def reference (a : ℝ) : Four := ![0,a,1-a,1]
def nodes (F : ℝ → ℝ) (a : ℝ) : Four := F ∘ reference a

def Interpolates (x y : Four) (f : ℝ → ℝ) : Prop := ∀ i, f (x i) = y i

def Unisolvent (F : ℝ → ℝ) (x : Four) : Prop :=
  ∀ y : Four, ∃ f : ℝ → ℝ, Space F f ∧ Interpolates x y f ∧
    ∀ g, Space F g → Interpolates x y g → EqOn g f I

def Exact (F : ℝ → ℝ) (x w : Four) : Prop :=
  ∀ f : ℝ → ℝ, Space F f →
    IntervalIntegrable f volume 0 1 ∧
    (∫ t in (0:ℝ)..1, f t) = ∑ i, w i * f (x i)

def Oscillates (F : ℝ → ℝ) (x : Four) (s : ℝ → ℝ) : Prop :=
  Space F s ∧ ∀ i, s (x i) = (-1 : ℝ) ^ i.val

def normOne (w : Four) : ℝ := ∑ i, |w i|
def uniform (s : ℝ → ℝ) : ℝ := sSup ((fun x => |s x|) '' I)
def total : ℝ := ∫ _ in (0:ℝ)..1, (1 : ℝ)

structure Instance (F : ℝ → ℝ) (x w : Four) (s : ℝ → ℝ) : Prop where
  geometry : Geometry F
  left : x 0 = 0
  right : x 3 = 1
  ordered : StrictMono x
  unisolvent : Unisolvent F x
  exactness : Exact F x w
  unique : ∀ v, Exact F x v → v = w
  alternating : Oscillates F x s

def UpperBound (F : ℝ → ℝ) : Prop :=
  ∀ x w s, Instance F x w s → normOne w ≤ uniform s * total

end SplineBounds
