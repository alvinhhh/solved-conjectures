import Init

/-! Support lengths from nonnegative coefficients, with bit rows for finite checks. -/
namespace LastGap

def value (w z : List Nat) : Nat := (List.zipWith (· * ·) w z).sum
def support (z : List Nat) : Nat := (z.filter (· != 0)).length

def Has (w : List Nat) (x k : Nat) : Prop :=
  ∃ z : List Nat, z.length = w.length ∧ value w z = x ∧ support z = k

def Gap (w : List Nat) (x d : Nat) : Prop :=
  0 < d ∧ ∃ j, Has w x j ∧ Has w x (j+d) ∧
    ∀ k, j < k → k < j+d → ¬ Has w x k

def Minimal (w : List Nat) : Prop :=
  w.Nodup ∧ (∀ a ∈ w, 0 < a) ∧ ∀ a ∈ w, ∀ k, ¬ Has (w.erase a) a k

def Numerical (w : List Nat) : Prop :=
  (∃ k, Has w 0 k) ∧
  (∀ x y, (∃ k, Has w x k) → (∃ k, Has w y k) → ∃ k, Has w (x+y) k) ∧
  (∃ N, ∀ x ≥ N, ∃ k, Has w x k)

/-- Bits numbered 0 up to W - 1. -/
def mask (W : Nat) := (1 <<< W) - 1

/-- In round i, optionally add 2^i copies of a. -/
def spread (W a : Nat) : Nat → Nat → Nat
  | 0, z => z
  | i+1, z =>
    let y := spread W a i z
    y ||| ((y <<< (a * (1 <<< i))) &&& mask W)

/-- Add at least one copy and at most 2^s copies. -/
def takePos (W s a z : Nat) := spread W a s ((z <<< a) &&& mask W)

def row (L : List Nat) (k : Nat) := L[k]?.getD 0

def grow (W s a prev : Nat) : List Nat → List Nat
  | [] => [takePos W s a prev]
  | x::xs => (x ||| takePos W s a prev) :: grow W s a x xs

def rows (W s : Nat) : List Nat → List Nat
  | [] => [1]
  | a::w => grow W s a 0 (rows W s w)

def Fits (W s : Nat) (w : List Nat) : Prop := ∀ a ∈ w, W ≤ a * 2^s

end LastGap
