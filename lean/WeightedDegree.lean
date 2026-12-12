import Mathlib.Data.Nat.Basic

namespace BinomialRows.Weighted

theorem triangular_gap (d : ℕ) :
    (d + 1) * (d + 2) / 2 = d * (d - 1) / 2 + (2 * d + 1) := by
  cases d with
  | zero => decide
  | succ d =>
    rw [Nat.succ_sub_one]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

/-- Recover the degree difference after replacing the cell length by its
lower bound and cancelling the common positive power of the word length. -/
theorem degree {n p d E D ℓ A K C S : ℕ} (hn : 0 < n) (hsize : n ≤ A * ℓ)
    (hdeg : E = D + (2 * d + 1)) (h : (ℓ ^ E) ^ p ≤ C * S * (K * n ^ D) ^ p) :
    n ^ ((2 * d + 1) * p) ≤ C * S * (K * A ^ E) ^ p := by
  have hp : 0 < (n ^ D) ^ p :=
    Nat.pow_pos_iff.mpr (Or.inl (Nat.pow_pos_iff.mpr (Or.inl hn)))
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = (n ^ E) ^ p := by
      rw [Nat.pow_mul n (2 * d + 1), ← Nat.mul_pow, ← Nat.pow_add, ← hdeg]
    _ ≤ ((A * ℓ) ^ E) ^ p :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left hsize E) p
    _ = (A ^ E) ^ p * (ℓ ^ E) ^ p := by rw [Nat.mul_pow A, Nat.mul_pow]
    _ ≤ (A ^ E) ^ p * (C * S * (K * n ^ D) ^ p) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [Nat.mul_pow K, Nat.mul_pow K]; ac_rfl

end BinomialRows.Weighted
