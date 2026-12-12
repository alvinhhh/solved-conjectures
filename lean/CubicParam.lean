import Mathlib.Data.Nat.GCD.Basic

/-! The actual phase numerator is twice the stored index. -/
namespace BinomialRows.Cubic

structure Param where
  u : ℕ
  h : ℕ
  v : ℕ
  deriving DecidableEq

def Valid (B : ℕ) (a : Param) : Prop :=
  0 < a.u ∧ a.u < a.h ∧ a.h ≤ B ∧ a.u.Coprime a.h ∧ 2*a.v < a.h

def Higher (a b : Param) : Prop :=
  b.u * a.h < a.u * b.h ∨ (a.u = b.u ∧ a.h = b.h ∧ b.v < a.v)

def level (a : Param) (z : ℤ) : ℤ :=
  3*z + ((a.u : ℤ)*z + 2*(a.v : ℤ)) / (a.h : ℤ)

def blend (a b : Param) (z : ℤ) : ℤ :=
  if z ≤ 0 then level a z else level b z

def Jump (B : ℕ) (a b : Param) : Prop :=
  ∃ i j e : ℤ, -(8*(B : ℤ)) ≤ i ∧ 0 < e ∧ i + e < j ∧ j + e ≤ 8*(B : ℤ) ∧
    blend a b (i+e) + blend a b j = blend a b i + blend a b (j+e) + 2

end BinomialRows.Cubic
