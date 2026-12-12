import Mathlib.Data.Nat.Basic

namespace TernaryRows

structure Valid (N a b q h d : ℕ) : Prop where
  large : 3 ≤ N
  a_low : 24*N ≤ a
  a_high : a ≤ 32*N
  a_step : 8 ∣ a
  b_low : 2*N+1 ≤ b
  b_high : b ≤ 4*N-1
  b_step : b%2 = 1
  q_low : 1 ≤ q
  q_high : q ≤ N
  h_low : 3*N+1 ≤ h
  h_high : h ≤ 4*N
  d_low : 2 ≤ d
  d_high : d ≤ 2*N
  d_step : 2 ∣ d

def High (a b q h d e f : ℕ) : Prop :=
  a*b + (d+f)*min e (b+q) ≤ 3*a*min e (b+q) + h

end TernaryRows
