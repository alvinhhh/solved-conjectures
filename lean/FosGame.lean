import FosNarrow
import FosRank
import FosCube
import SSIDefs

/-! Independent uniform samples, normalized weights and power at a given rank. -/

namespace Fos
open MeasureTheory Finset SSI
noncomputable section

/-- Divide the raw observations by their sum. -/
def weights {n : ℕ} (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  raw (y i) / ∑ j, raw (y j)

/-- Select the voter of rank k in increasing order.
Ties are irrelevant on a set of full product measure. -/
def pivot {n : ℕ} (k : ℕ) (y : Fin n → ℝ) (q : ℝ) : ℝ :=
  ∑ i, if ranked y k i then phi (V false (weights y) q) i else 0

/-- Expected power at an interior quota. -/
def power (n k : ℕ) (q : ℝ) : ℝ :=
  ∫ y, pivot k y q ∂cube n

/-- Main term at p = 1/2. -/
def prediction (n k : ℕ) : ℝ :=
  ∫ y, raw (rankValue y k) / ((n:ℝ) * mix (rankValue y k)) ∂cube n

/-- Scaled discrepancy for the lower median in an electorate of 2k voters. -/
def discrepancy (k : ℕ) (q : ℝ) : ℝ :=
  ((2*k:ℕ):ℝ)^2 * (power (2*k) k q - prediction (2*k) k)

end
end Fos

#print axioms Fos.weights
#print axioms Fos.pivot
#print axioms Fos.power
#print axioms Fos.prediction
#print axioms Fos.discrepancy
