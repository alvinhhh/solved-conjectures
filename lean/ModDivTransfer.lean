import ModDivDigit
import Mathlib.Tactic.Ring

/-! An arithmetic conversion for a denominator within M times D of C times D. -/
namespace DigitTransfer
variable {U B C D M t : ℕ}

/-- The single factor C + 2M makes the denominator approximation one-sided. -/
theorem bracket (hC : 2 * M ≤ C)
    (lo : C * D ≤ B + M * D) (hi : B ≤ C * D + M * D) :
    C * (C * D) ≤ (C + 2 * M) * B ∧
    (C + 2 * M) * B ≤ (C + 4 * M) * (C * D) := by
  have herr : (C + 2 * M) * (M * D) ≤ 2 * M * (C * D) := by
    calc
      _ ≤ (C + C) * (M * D) := Nat.mul_le_mul_right _ (Nat.add_le_add_left hC C)
      _ = _ := by ring
  have hlow := Nat.mul_le_mul_left (C + 2 * M) lo
  have hupp := Nat.mul_le_mul_left (C + 2 * M) hi
  rw [Nat.mul_add (C + 2 * M) B, Nat.add_mul C (2 * M) (C * D)] at hlow
  rw [Nat.mul_add (C + 2 * M) (C * D), Nat.add_mul C (2 * M) (C * D)] at hupp
  have heq : (C + 4 * M) * (C * D) = C * (C * D) + 2 * (2 * M * (C * D)) := by ring
  omega

/-- Two ordinary div-mod extractions imply a mod-div formula with no additive correction. -/
theorem mod_div (hB : 0 < B) (hC : 4 * M + 1 ≤ C)
    (lo : C * D ≤ B + M * D) (hi : B ≤ C * D + M * D)
    (ht : (C * U / B) % C = t)
    (hkt : ((4 * M + 1) * (C * U) / B) % C = (4 * M + 1) * t) :
    ((C + 2 * M) * U % ((C + 2 * M) * B)) / (C * D) = t := by
  have hpos : 0 < C := by omega
  obtain ⟨hlo, hhi⟩ := bracket (by omega : 2 * M ≤ C) lo hi
  obtain ⟨hl, hu, hsmall⟩ := scaled_digit hB (Nat.succ_pos (4 * M)) hC ht hkt
  rw [Nat.mul_mod_mul_left]
  apply Nat.div_eq_of_lt_le
  · apply Nat.le_of_mul_le_mul_left _ hpos
    calc
      C * (t * (C * D)) = t * (C * (C * D)) := by ring
      _ ≤ t * ((C + 2 * M) * B) := Nat.mul_le_mul_left t hlo
      _ = (C + 2 * M) * (t * B) := by ring
      _ ≤ (C + 2 * M) * (C * (U % B)) := Nat.mul_le_mul_left _ hl
      _ = _ := by ring
  · let K := 4 * M + 1
    have bound : (K * t + 1) * (C + 4 * M) ≤ K * C * (t + 1) := by
      calc
        _ = K * C * t + C + (K * t + 1) * (4 * M) := by ring
        _ ≤ K * C * t + C + C * (4 * M) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hsmall) _
        _ = _ := by dsimp [K]; ring
    apply Nat.lt_of_mul_lt_mul_left (a := K * C)
    calc
      K * C * ((C + 2 * M) * (U % B)) = (C + 2 * M) * (K * (C * (U % B))) := by ring
      _ < (C + 2 * M) * ((K * t + 1) * B) :=
        Nat.mul_lt_mul_of_pos_left hu (by omega)
      _ = (K * t + 1) * ((C + 2 * M) * B) := by ring
      _ ≤ (K * t + 1) * ((C + 4 * M) * (C * D)) := Nat.mul_le_mul_left _ hhi
      _ = ((K * t + 1) * (C + 4 * M)) * (C * D) := by ring
      _ ≤ (K * C * (t + 1)) * (C * D) := Nat.mul_le_mul_right _ bound
      _ = _ := by ring

end DigitTransfer
