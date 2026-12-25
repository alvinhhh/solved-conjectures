import Mathlib.Tactic.Ring

/-! All exponential comparisons use natural numbers. -/
namespace PairGap

private theorem bound_three (k : ℕ) :
    (3 : ℕ) ^ (20000 * k) ≤ 2 ^ (31875 * k) := by
  rw [show 20000 * k = 32 * (625 * k) by omega,
      show 31875 * k = 51 * (625 * k) by omega, pow_mul, pow_mul (2 : ℕ) 51]
  exact Nat.pow_le_pow_left (by decide : (3 : ℕ) ^ 32 ≤ 2 ^ 51) _

private theorem amplify {p S Z : ℕ} (h : 4 ^ p * S ≤ 3 ^ p * Z) (n : ℕ) :
    4 ^ (n * p) * S ^ n ≤ 3 ^ (n * p) * Z ^ n := by
  have h' := Nat.pow_le_pow_left h n
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm p] at h'
  exact h'

private theorem pair_loss {p S Z : ℕ} (h : 4 ^ p * S ≤ 3 ^ p * Z) :
    2 ^ (40000 * p) * S ^ 20000 ≤ 2 ^ (31875 * p) * Z ^ 20000 := by
  have h' := amplify h 20000
  have e : (2 : ℕ) ^ (40000 * p) = 4 ^ (20000 * p) := by
    rw [show 40000 * p = 2 * (20000 * p) by omega, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
  rw [e]
  exact h'.trans (Nat.mul_le_mul_right _ (bound_three p))

/-- The last hypothesis is the quantitative matching estimate after taking
the 20000th power and clearing the denominator of the double-edge factor.
For S > 0 the conclusion says m - 4g ≤ 20000 (m / 4 - log₂ S). -/
theorem stability_power {m B b q a p g S Z : ℕ}
    (mass : m = B + a) (charge : q ≤ 2 * a)
    (loss : m - 4 * g ≤ b + 17 * a + 8 * p)
    (pairs : 4 ^ p * S ≤ 3 ^ p * Z)
    (quantitative : 2 ^ (b + 30000 * q) * Z ^ 20000 ≤
      2 ^ (5000 * B) * 3 ^ (20000 * q)) :
    2 ^ (m - 4 * g) * S ^ 20000 ≤ 2 ^ (5000 * m) := by
  have graph : 2 ^ (b + 30000 * q) * Z ^ 20000 ≤
      2 ^ (5000 * B + 31875 * q) := by
    rw [pow_add (2 : ℕ) (5000 * B)]
    exact quantitative.trans (Nat.mul_le_mul_left _ (bound_three q))
  let d := 31875 * p + 31875 * q + 5000 * B
  let t := b + 30000 * q + 40000 * p
  have he : d + (m - 4 * g) ≤ t + 5000 * m := by
    unfold d t
    omega
  have hb : 2 ^ t * S ^ 20000 ≤ 2 ^ d := by
    calc
      _ = 2 ^ (b + 30000 * q) * (2 ^ (40000 * p) * S ^ 20000) := by
        unfold t
        rw [pow_add, mul_assoc]
      _ ≤ 2 ^ (b + 30000 * q) * (2 ^ (31875 * p) * Z ^ 20000) :=
        Nat.mul_le_mul_left _ (pair_loss pairs)
      _ = 2 ^ (31875 * p) * (2 ^ (b + 30000 * q) * Z ^ 20000) := mul_left_comm _ _ _
      _ ≤ 2 ^ (31875 * p) * 2 ^ (5000 * B + 31875 * q) := Nat.mul_le_mul_left _ graph
      _ = 2 ^ d := by rw [← pow_add]; congr 1; unfold d; omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ t from Nat.pow_pos (by decide))
  calc
    _ = (2 ^ t * S ^ 20000) * 2 ^ (m - 4 * g) := by rw [mul_assoc, mul_comm (S ^ 20000)]
    _ ≤ 2 ^ d * 2 ^ (m - 4 * g) := Nat.mul_le_mul_right _ hb
    _ ≤ _ := by rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by decide) he

end PairGap

#print axioms PairGap.stability_power
