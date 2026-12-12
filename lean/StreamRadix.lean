import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

/-! Encoding a narrow set of integer coefficients by residues. -/
namespace BinomialRows.Stream

def radix (W B D : ℕ) := W / D + B + 1

theorem narrow {B D R x y : ℕ} (hb : 0 < B) (hd : 0 < D)
    (h : (x/B)*D ≤ (y/B)*D + R) :
    x < y + radix (R*B) B D := by
  have he : x / B * D * B ≤ (y / B * D + R) * B := Nat.mul_le_mul_right _ h
  rw [Nat.add_mul,Nat.mul_right_comm (x/B),Nat.mul_right_comm (y/B)] at he
  have e : (x / B * B - y) * D ≤ R * B := by
    have hg := Nat.mul_le_mul_right D (Nat.div_mul_le_self y B)
    rw [Nat.sub_mul]
    omega
  have hg := (Nat.le_div_iff_mul_le hd).mpr e
  have hx := Nat.mod_add_div x B
  rw [Nat.mul_comm B] at hx
  have hr := Nat.mod_lt x hb
  unfold radix
  omega

theorem radix_size {A B D : ℕ} (hb : 0 < B) (hd : D ≤ A) (W : ℕ) :
    radix (W*A*B) B D * D ≤ (W+2)*A*B := by
  have he := Nat.div_mul_le_self (W*A*B) D
  have ht := Nat.mul_le_mul_right D (show B+1 ≤ 2*B by omega)
  have hs := Nat.mul_le_mul_left (2*B) hd
  calc
    _ = W*A*B/D * D + (B+1)*D := by unfold radix; ring
    _ ≤ W*A*B + 2*B*A := Nat.add_le_add he (ht.trans hs)
    _ = (W+2)*A*B := by ring

theorem recover_mod {x y m : ℕ} (h : x < y+m) (g : y < x+m)
    (e : x%m = y%m) : x = y := by
  have hx := Nat.mod_add_div x m
  have hy := Nat.mod_add_div y m
  rcases lt_trichotomy (x/m) (y/m) with he | he | he
  · have hm := Nat.mul_le_mul_left m he
    rw [Nat.mul_succ] at hm
    omega
  · rw [he] at hx
    omega
  · have hm := Nat.mul_le_mul_left m he
    rw [Nat.mul_succ] at hm
    omega

end BinomialRows.Stream

#print axioms BinomialRows.Stream.radix
#print axioms BinomialRows.Stream.narrow
#print axioms BinomialRows.Stream.radix_size
#print axioms BinomialRows.Stream.recover_mod
