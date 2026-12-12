import ElephantHalfLine

open MeasureTheory Real Set Elephant.Inversion
noncomputable section
namespace Elephant.Interpolation

abbrev SeqR := ℕ → ℝ

def mix (F G : SeqR) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (n+1), F i * G (n-i)) / (n+1 : ℝ)

def flipSeq (F : SeqR) (n : ℕ) : ℝ := (-1)^n * F n
def atom (x : ℝ) (n : ℕ) : ℝ := x^n
def moment (f : ℝ → ℝ) (n : ℕ) : ℝ := ∫ x, x^n * f x
def weight (b x : ℝ) : ℝ := |x| ^ (-b)
def cost (b : ℝ) (f : ℝ → ℝ) : ℝ := ∫ x, weight b x * |f x|

structure Density (b : ℝ) (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  support : ∀ x, 1 < |x| → f x = 0
  int : Integrable f
  weighted : Integrable (fun x => weight b x * |f x|)

def Small (K : ℝ) (F : SeqR) : Prop :=
  ∃ f : ℝ → ℝ, Density (3/4) f ∧ cost (3/4) f ≤ K ∧ moment f = F

def Regular (K : ℝ) (F : SeqR) : Prop :=
  ∃ C : ℝ, ∃ h : ℝ → ℝ, |C| ≤ K ∧ Weighted (3/2) h ∧ wnorm (3/2) h ≤ K ∧
    ∀ n : ℕ, F (2*n) = C / ((2*n : ℕ) + 1 : ℝ) + lap h ↑(2*n)

def base (b : ℝ) : ℝ := 1/(1+b)
def total (b : ℝ) (F : SeqR) (n : ℕ) := base b + F n
def rhs (b : ℝ) (F : SeqR) : SeqR :=
  (1+b) • mix F F + b • mix (flipSeq F) F +
  (b*base b) • (mix (atom (-1)) F + mix (atom 1) (flipSeq F) +
    base b • mix (atom (-1)) (atom 1)) -
  (2*b) • mix (atom 0) (total b F)

def Solves (G F : SeqR) : Prop :=
  ∃ k : ℝ, ∀ n, F n - 2 * mix (atom 1) F n =
    G n + k * mix (atom (-1)) (atom 1) n

def coeff (a : ℝ) (i : ℕ) := if Even i then (1:ℝ) else a

structure GLRS (a : ℝ) (m : SeqR) : Prop where
  zero : m 0 = 1
  one : m 1 = 1
  step : ∀ n : ℕ, 2 ≤ n → (n*a - coeff a n) * m n =
    ∑ i ∈ Finset.Ico 1 n, coeff a i * m i * m (n-i)

end Elephant.Interpolation
