import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite lists encode all deficit sequences by allowing trailing zeroes. -/
namespace Deficit

def mass : List ℕ → ℤ
  | [] => 0
  | x :: xs => (x : ℤ) + mass xs

def weight : List ℕ → ℤ
  | [] => 0
  | x :: xs => (x : ℤ) + mass xs + weight xs

def squares : List ℕ → ℤ
  | [] => 0
  | x :: xs => (x : ℤ)^2 + squares xs

def F (t D : ℤ) (u : List ℕ) : ℤ :=
  (t + mass u)^2 - (t+D)*t - squares u - weight u

def score (t D q m : ℤ) : ℤ := (2*t-1)*q - t*D + 2*m*(q-t-2*m)

def radicand (t D : ℤ) : ℤ := t*D + (t-1)*(2*t-1)

def ceilRoot (t D : ℤ) : ℤ := (Nat.sqrt ((4*radicand t D - 1).toNat) : ℤ) + 1

def corrected (t D : ℤ) : ℤ :=
  let z := ceilRoot t D
  if z % 4 = 0 ∧ z^2 = 4*radicand t D then z+1 else z

def qStar (t D : ℤ) : ℤ := corrected t D - 3*t + 2

end Deficit

#print axioms Deficit.mass
#print axioms Deficit.weight
#print axioms Deficit.squares
#print axioms Deficit.F
#print axioms Deficit.score
#print axioms Deficit.radicand
#print axioms Deficit.ceilRoot
#print axioms Deficit.corrected
#print axioms Deficit.qStar
