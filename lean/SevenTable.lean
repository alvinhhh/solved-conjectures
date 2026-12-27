import Mathlib.Data.Int.Basic
import Mathlib.Data.Fin.Basic

/-! The two integral certificates for the three draws, including strict rows. -/

namespace SevenCoupons

def eta : ℕ → ℤ
  | 0 => -1
  | 1 => 0
  | _ => 1

def alpha : ℕ → ℤ
  | 0 => -9
  | 1 => -2
  | 2 => 0
  | _ => 18

def innerWeight : ℕ → ℤ
  | 1 => 2
  | 2 => 3
  | _ => 0

def outerWeight : ℕ → ℤ
  | 0 => 18
  | 1 => 13
  | 2 => 12
  | _ => 0

def oneOnly (a : ℕ) : ℤ := if a = 1 then 1 else 0

def inside (a b h : ℕ) : ℤ := 3 * (h : ℤ) - a * (b : ℤ)

def outside (a b c h : ℕ) : ℤ :=
  4 * ((c : ℤ) - h) - (3 - (a : ℤ)) * (3 - (b : ℤ))

def omitRow (a b c h : ℕ) : ℤ :=
  2916 * eta a * eta b + oneOnly a * oneOnly b *
    (2916 * inside a b h + 729 * h * outside a b c h)

def drawRow (a b c h : ℕ) : ℤ :=
  4 * alpha a * alpha b + 96 * innerWeight a * innerWeight b * inside a b h +
    5 * outerWeight a * outerWeight b * outside a b c h

def cycleTotal (K : ℕ → ℕ → ℕ → ℕ → ℤ) (a b c h : ℕ) : ℤ :=
  K a b c h + K c a b h + K b c a h

def omitRest (a b c h : ℕ) : ℤ :=
  8748 - 11664 * (if h = 0 then 1 else 0) - cycleTotal omitRow a b c h

def drawRest (a b c h : ℕ) : ℤ :=
  3888 - 11664 * (if 9 + h = 7 + a + b + c then 1 else 0) - cycleTotal drawRow a b c h

abbrev regions (a b c h : ℕ) : Prop :=
  h ≤ a ∧ h ≤ b ∧ h ≤ c ∧ a + b ≤ 3 + h ∧ a + c ≤ 3 + h ∧ b + c ≤ 3 + h ∧
    9 + h ≤ 7 + a + b + c

abbrev good (a b c h : ℕ) : Prop :=
  regions a b c h → 0 ≤ omitRest a b c h ∧ 0 ≤ drawRest a b c h

theorem bounded_rows : ∀ a b c h : Fin 4, good a b c h := by
  decide +kernel

theorem table (a b c h : ℕ) (ha : a ≤ 3) (hb : b ≤ 3) (hc : c ≤ 3)
    (hr : regions a b c h) : 0 ≤ omitRest a b c h ∧ 0 ≤ drawRest a b c h :=
  bounded_rows ⟨a, Nat.lt_succ_of_le ha⟩ ⟨b, Nat.lt_succ_of_le hb⟩
    ⟨c, Nat.lt_succ_of_le hc⟩ ⟨h, Nat.lt_succ_of_le (Nat.le_trans hr.1 ha)⟩ hr

theorem strict_rows : 0 < omitRest 1 1 1 0 ∧ 0 < omitRest 1 2 2 1 ∧
    0 < drawRest 1 1 3 1 := by decide

end SevenCoupons
