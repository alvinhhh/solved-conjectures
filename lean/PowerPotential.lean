import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Potential functions for the upper bound on distinct rational powers.
The cut indices are natural numbers. All costs, including differences of
endpoints, are real. The functions also cover the initial pair (0,0). -/
noncomputable section
namespace RationalPower.Balance

def mid (j : ℕ) : ℝ := (j : ℝ) + 1 / 2
def isum (a b : ℕ) (g : ℕ → ℝ) : ℝ := ∑ j ∈ Finset.Ico a b, g j
def pos (x : ℝ) : ℝ := max 0 x

def charge (j p : ℕ) : ℝ := min (p : ℝ) (pos (mid j - (p : ℝ)))
def energy (p v : ℕ) : ℝ :=
  (pos ((v : ℝ) - p) ^ 2 - pos ((v : ℝ) - 2 * p) ^ 2) / 2

def c (φ : ℝ) := 6 - 7 / 2 * φ
def d (φ : ℝ) := 26 - 16 * φ
def kappa (φ : ℝ) := 1 + φ
def L (φ u v : ℝ) := d φ * u * (u - kappa φ * v)
def J (φ u v : ℝ) := d φ * u * (kappa φ * v - φ * u)
def R (φ u v : ℝ) := max 0 (L φ u v)
def B (φ u v : ℝ) := max (R φ u v) (min (J φ u v) (13 / 500 * u ^ 2))
def G (x y : ℝ) := 3 / 2 * y ^ 2 - 1 / 2 * pos (2*y-x) ^ 2
def W (φ x y : ℝ) := c φ * ((x+y)^2 - x^2)
def uncapped (j p : ℕ) := min (397 / 1000 * mid j) (mid j - 33 / 40 * (p : ℝ))
def q (j p : ℕ) := min (uncapped j p) (p : ℝ)

theorem golden_bounds {φ : ℝ} (hp : 1 < φ) (he : φ^2 = φ+1) :
    161803/100000 < φ ∧ φ < 161804/100000 := by
  constructor
  · by_contra! h
    nlinarith only [he, mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ φ + 161803/100000 - 1 by linarith only [hp])]
  · by_contra! h
    nlinarith only [he, mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ φ + 161804/100000 - 1 by linarith only [hp])]

end RationalPower.Balance
end
