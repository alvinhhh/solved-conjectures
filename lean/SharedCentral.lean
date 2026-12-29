import SharedModel
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

namespace OrderCover

theorem central_pos (d : ℕ) : 0 < M d :=
  Nat.choose_pos (Nat.div_le_self d 2)

private theorem splitIndex (d : ℕ) : ∃ k, d = 2*k ∨ d = 2*k+1 :=
  ⟨d / 2, by omega⟩

private theorem oddCentral (k : ℕ) :
    (k+1) * M (2*k+1) = (2*k+1) * M (2*k) := by
  unfold M
  rw [show (2*k+1)/2 = k by omega, show (2*k)/2 = k by omega,
    Nat.add_one_mul_choose_eq, Nat.choose_symm_half, Nat.mul_comm (k+1)]

private theorem nextEven (k : ℕ) : M (2*(k+1)) = 2 * M (2*k+1) := by
  unfold M
  rw [show (2*(k+1))/2 = k+1 by omega, show (2*k+1)/2 = k by omega,
    show 2*(k+1) = 2*k+1+1 by omega, Nat.choose_succ_succ',
    Nat.choose_symm_half, ← two_mul]

theorem central_mono (d : ℕ) : M (d+1) ≤ 2*M d := by
  obtain ⟨k, rfl | rfl⟩ := splitIndex d
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < k+1 by omega)
    rw [oddCentral, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [show 2*k+1+1 = 2*(k+1) by omega, nextEven]

private theorem scaleStep (d : ℕ) : 2 * ((d+1) * M d) ≤ (d+1+1) * M (d+1) := by
  obtain ⟨k, rfl | rfl⟩ := splitIndex d
  · rw [← oddCentral, ← Nat.mul_assoc, show 2*(k+1) = 2*k+1+1 by omega]
  · rw [show 2*k+1+1 = 2*(k+1) by omega, nextEven]
    calc
      _ = 2*(k+1) * (2*M (2*k+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)

theorem central_scale (d r : ℕ) : (d+1)*2^r*M d ≤ (d+r+1)*M (d+r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      _ = 2 * ((d+1)*2^r*M d) := by rw [pow_succ]; ring
      _ ≤ _ := (Nat.mul_le_mul_left 2 ih).trans (scaleStep (d+r))

private theorem evenSquare (k : ℕ) :
    (k+1)^2 * M (2*(k+1))^2 = 4 * (2*k+1)^2 * M (2*k)^2 := by
  rw [nextEven, ← mul_pow, mul_left_comm (k+1) 2, oddCentral]
  ring

private theorem evenLower (k : ℕ) (hk : 0 < k) :
    16^k ≤ 4*k*M (2*k)^2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      decide
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k+1 by omega)
    calc
      _ = 16*(k+1)*16^k := by rw [pow_succ]; ring
      _ ≤ 16*(k+1)*(4*k*M (2*k)^2) :=
        Nat.mul_le_mul_left _ (ih (Nat.pos_of_ne_zero h))
      _ ≤ 16*(k+1)*(4*k*M (2*k)^2) + 16*M (2*k)^2 := Nat.le_add_right _ _
      _ = 4 * (4 * (2*k+1)^2 * M (2*k)^2) := by ring
      _ = _ := by rw [← evenSquare]; ring

private theorem evenUpper (k : ℕ) : (2*k+1)*M (2*k)^2 ≤ 16^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (show 0 < k+1 by omega) (n := 2))
    calc
      _ = (2*(k+1)+1) * ((k+1)^2 * M (2*(k+1))^2) := by ring
      _ = (2*(k+1)+1) * (4 * (2*k+1)^2 * M (2*k)^2) := by rw [evenSquare]
      _ ≤ _ + 4 * ((2*k+1)*M (2*k)^2) := Nat.le_add_right _ _
      _ = (k+1)^2 * 16 * ((2*k+1)*M (2*k)^2) := by ring
      _ ≤ (k+1)^2 * 16 * 16^k := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ]; ring

theorem central_lower (d : ℕ) : 4^d ≤ 2*(d+1)*(M d)^2 := by
  obtain ⟨k, rfl | rfl⟩ := splitIndex d
  · by_cases h : k = 0
    · subst k
      decide
    calc
      _ = 16^k := by rw [pow_mul, show (4 : ℕ)^2 = 16 by decide]
      _ ≤ 4*k*M (2*k)^2 := evenLower k (Nat.pos_of_ne_zero h)
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
    calc
      _ = 16^(k+1) := by rw [pow_succ 4, pow_mul, pow_succ 16]; ring
      _ ≤ 4*(k+1)*M (2*(k+1))^2 := evenLower (k+1) (by omega)
      _ = _ := by rw [nextEven]; ring

theorem central_upper (d : ℕ) : (d+1)*(M d)^2 ≤ 2*4^d := by
  obtain ⟨k, rfl | rfl⟩ := splitIndex d
  · rw [pow_mul]
    exact (evenUpper k).trans (by change 16^k ≤ 2*16^k; omega)
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
    calc
      _ = (2*k+1+1) * M (2*(k+1))^2 := by rw [nextEven]; ring
      _ ≤ (2*(k+1)+1) * M (2*(k+1))^2 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 16^(k+1) := evenUpper (k+1)
      _ ≤ 2*16^(k+1) := by omega
      _ = _ := by rw [pow_succ 4, pow_mul, pow_succ 16]; ring

end OrderCover
