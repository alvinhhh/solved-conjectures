import RunBasic

/-! Splitting marked weights at a common threshold. -/
namespace RunLength
open Finset

def threshold (n : ℕ) := max 2 (2*((n+2)/7)-3)

def charge (n d : ℕ) := min (threshold n) (max 2 (2*d-1))

def markCost (n : ℕ) : ℕ := ∑ d ∈ Ico 1 n, charge n d

def excess (n p : ℕ) := 2*p-1-threshold n

def overflowCost (n : ℕ) : ℕ :=
  ∑ p ∈ Icc 2 (n/2), ((n+2)/(p+1)-1) * excess n p

/-- A term bounding the contribution at multiplicity k in the tail estimate. -/
def piece (k x r : ℕ) : ℕ :=
  let t := (7-k)*(5+x)+r
  t * (t+k)

def excessCap (x r : ℕ) : ℕ :=
  900 * piece 2 x r + 400 * piece 3 x r + 225 * piece 4 x r +
    144 * piece 5 x r + 100 * piece 6 x r

end RunLength
