import Mathlib.Data.Nat.Basic

namespace BinomialRows.Weighted

theorem scale {F S G M r L D : ℕ} (hF : 0 < F)
    (hpath : F ^ (F * r) ≤ S ^ (F * r) * G ^ F * M)
    (hm : L ^ (F * r) * M ≤ (F * D) ^ (F * r)) :
    L ^ r ≤ G * (S * D) ^ r := by
  apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hF)).mp
  have hp : 0 < F ^ (F * r) := Nat.pow_pos_iff.mpr (Or.inl hF)
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [← Nat.pow_mul' L, Nat.mul_pow G, ← Nat.pow_mul' (S * D)]
  calc
    _ ≤ S ^ (F * r) * G ^ F * M * L ^ (F * r) := Nat.mul_le_mul_right _ hpath
    _ = S ^ (F * r) * G ^ F * (L ^ (F * r) * M) := by ac_rfl
    _ ≤ S ^ (F * r) * G ^ F * (F * D) ^ (F * r) := Nat.mul_le_mul_left _ hm
    _ = _ := by rw [Nat.mul_pow F, Nat.mul_pow S]; ac_rfl

theorem absorb {L r G S D C : ℕ} (hr : 0 < r) (hG : G ≤ C ^ r)
    (h : L ^ r ≤ G * (S * D) ^ r) : L ≤ C * S * D := by
  apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hr)).mp
  rw [Nat.mul_assoc C, Nat.mul_pow C]
  exact Nat.le_trans h (Nat.mul_le_mul_right _ hG)

end BinomialRows.Weighted
