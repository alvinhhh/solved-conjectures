import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Radices for the comb model of the gamma ratio A347855. -/
namespace CombModel

/-- Number of entries divisible by a given integer. -/
def hits (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => (if d ∣ a then 1 else 0) + hits d l

/-- The list of radices from one through n. -/
def steps : ℕ → List ℕ
  | 0 => []
  | n + 1 => (n+1) :: steps n

/-- The two insertion radices at each stage, recorded in reverse stage order. -/
def slots (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | j+1 => (n + 3*j + 2) :: (n + 3*j + 1) :: slots n j

/-- The stages where the parent is forced to come last. -/
def forced (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | j+1 => (n + 3*j + 3) :: forced n j

/-- A comparison preserves the product and puts the multiple before the divisor. -/
def put (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: l => Nat.lcm a b :: put (Nat.gcd a b) l

/-- Insertion sort in the divisibility lattice. -/
def arrange : List ℕ → List ℕ
  | [] => []
  | a :: l => put a (arrange l)

/-- The quotient alphabet at each position in two nested radix chains. -/
def residual : List ℕ → List ℕ → List ℕ
  | a :: l, b :: r => (a / b) :: residual l r
  | _, _ => []

end CombModel

#print axioms CombModel.hits
#print axioms CombModel.steps
#print axioms CombModel.slots
#print axioms CombModel.forced
#print axioms CombModel.put
#print axioms CombModel.arrange
#print axioms CombModel.residual
