import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-! Extraction of the two arithmetic progressions from the modular identities. -/

namespace DissectionSeries

open PowerSeries Finset

variable {R : Type*} [CommRing R]

noncomputable def takeSection (d r : ℕ) (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => coeff (d * n + r) f

theorem take_coeff (d r n : ℕ) (f : PowerSeries R) :
    coeff n (takeSection d r f) = coeff (d * n + r) f := by
  rw [takeSection, coeff_mk]

def stretch (d r : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (d * p.1, d * p.2 + r)

theorem stretch_injective {d r : ℕ} (hd : d ≠ 0) : Function.Injective (stretch d r) := by
  rintro ⟨i,j⟩ ⟨a,b⟩ h
  simp only [stretch, Prod.mk.injEq, Nat.add_right_cancel_iff] at h
  exact Prod.ext (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) h.1)
    (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) h.2)

theorem stretch_subset (d r n : ℕ) :
    (antidiagonal n).image (stretch d r) ⊆ antidiagonal (d * n + r) := by
  intro p hp
  obtain ⟨⟨i,j⟩, hij, rfl⟩ := mem_image.mp hp
  rw [mem_antidiagonal] at hij ⊢
  change d * i + (d * j + r) = d * n + r
  rw [← add_assoc, ← Nat.left_distrib, hij]

theorem stretch_missing {d r n : ℕ} (hr : r < d) {p : ℕ × ℕ}
    (hp : p ∈ antidiagonal (d * n + r))
    (hm : p ∉ (antidiagonal n).image (stretch d r)) : ¬ d ∣ p.1 := by
  obtain ⟨i,j⟩ := p
  simp only [mem_antidiagonal] at hp
  rintro ⟨k, hk⟩
  change i = d * k at hk
  subst i
  have hkn : k ≤ n := by
    by_contra hn
    have h := Nat.mul_le_mul_left d (show n + 1 ≤ k by omega)
    rw [Nat.mul_add, Nat.mul_one] at h
    omega
  have hh : d * k + d * (n - k) = d * n := by
    rw [← Nat.left_distrib, Nat.add_sub_of_le hkn]
  apply hm
  exact mem_image.mpr ⟨(k, n-k), mem_antidiagonal.mpr (Nat.add_sub_of_le hkn),
    Prod.ext rfl (show d * (n - k) + r = j by omega)⟩

/-- Extracting a residue commutes with multiplying by a series in X^d. -/
theorem take_mul {d r : ℕ} (hd : d ≠ 0) (hr : r < d) (f g : PowerSeries R) :
    takeSection d r (expand d hd f * g) = f * takeSection d r g := by
  apply PowerSeries.ext
  intro n
  rw [take_coeff, coeff_mul, coeff_mul]
  rw [← Finset.sum_subset (stretch_subset d r n) (by
    intro p hp hm
    rw [coeff_expand_of_not_dvd d hd f (stretch_missing hr hp hm), zero_mul])]
  rw [Finset.sum_image (stretch_injective hd).injOn]
  apply Finset.sum_congr rfl
  intro p _
  simp only [stretch, coeff_expand_mul, take_coeff]

noncomputable def shifted (h : ℕ) (hh : h ≠ 0) (r : ℕ) (f : PowerSeries R) :
    PowerSeries R := X ^ r * expand h hh f

theorem coeff_shifted (h : ℕ) (hh : h ≠ 0) (r n : ℕ) (f : PowerSeries R) :
    coeff (h * n + r) (shifted h hh r f) = coeff n f := by
  rw [shifted, coeff_X_pow_mul, coeff_expand_mul]

theorem recover {h d m r s : ℕ} (hh : h ≠ 0) (ha : h * m + r = d * s)
    {f g : PowerSeries R} (hu : takeSection d 0 (shifted h hh r f) = shifted h hh s g) :
    takeSection d m f = g := by
  apply PowerSeries.ext
  intro n
  have he : d * (h * n + s) + 0 = h * (d * n + m) + r := by
    calc
      _ = h * (d * n) + d * s := by ring
      _ = _ := by rw [← ha]; ring
  have hc := congrArg (coeff (h * n + s)) hu
  rw [take_coeff, he, coeff_shifted, coeff_shifted] at hc
  rw [take_coeff]
  exact hc

theorem prime_expand (p : ℕ) [Fact p.Prime] (hp : p ≠ 0) (f : PowerSeries (ZMod p)) :
    expand p hp f = f ^ p := by
  have h := PowerSeries.map_frobenius_expand (f := f) p hp
  rw [ZMod.frobenius_zmod, PowerSeries.map_id] at h
  exact h

theorem twice_three (f : PowerSeries R) :
    takeSection 3 0 (takeSection 3 0 f) = takeSection 9 0 f := by
  apply PowerSeries.ext
  intro n
  rw [take_coeff, take_coeff, take_coeff]
  rw [show 3 * (3 * n + 0) + 0 = 9 * n + 0 by omega]

/-- Clearing the mod-five product in (1.1) after the Euler factors are expanded. -/
theorem clear_five {a b c d G : PowerSeries (ZMod 5)} (ha : a ≠ 0) (hd : d ≠ 0)
    (hp : a^2 * expand 5 (by decide) b * d * expand 5 (by decide) c * G =
      b * (expand 5 (by decide) a)^2 * c * expand 5 (by decide) d) :
    expand 5 (by decide) (b * c) * G = a^8 * b * c * d^4 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ha) hd)
  calc
    _ = a^2 * expand 5 (by decide) b * d * expand 5 (by decide) c * G := by
      rw [map_mul]
      ring
    _ = _ := by rw [hp, prime_expand, prime_expand]; ring

/-- The first prediction from the eta identity at level 5760.
The four inputs a,b,c,d are the Euler products at 1,2,4,8. -/
theorem first_display {a b c d G K : PowerSeries (ZMod 5)}
    (ha : a ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hp : a^2 * expand 5 (by decide) b * d * expand 5 (by decide) c * G =
      b * (expand 5 (by decide) a)^2 * c * expand 5 (by decide) d)
    (hk : b * K = a^4 * c^3)
    (hu : takeSection 5 0 (shifted 12 (by decide) 23 (a^8 * b * c * d^4)) =
      shifted 12 (by decide) 7 (2 * K)) :
    b^2 * takeSection 5 1 G = 2 * a^4 * c^2 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := recover (m := 1) (by decide) (by decide) hu
  rw [← clear_five ha hd hp, take_mul (by decide) (by decide)] at h
  apply mul_left_cancel₀ hc
  calc
    _ = b * (b * c * takeSection 5 1 G) := by ring
    _ = 2 * (b * K) := by rw [h]; ring
    _ = _ := by rw [hk]; ring

/-- Clearing the mod-three product in (1.2), then multiplying by ninefold powers. -/
theorem clear_three {a b c d G : PowerSeries (ZMod 3)} (ha : a ≠ 0) (hc : c ≠ 0)
    (hp : a^2 * d * expand 3 (by decide) c * G =
      b * c^2 * expand 3 (by decide) a) :
    expand 9 (by decide) (c * d) * G = a * b * (c * d)^8 := by
  rw [prime_expand, prime_expand] at hp
  have h : c * d * G = a * b := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hc))
    calc
      _ = a^2 * d * c^3 * G := by ring
      _ = _ := by rw [hp]; ring
  have h9 : expand 9 (by decide) (c * d) = (c * d)^9 := by
    calc
      _ = expand 3 (by decide) (expand 3 (by decide) (c*d)) :=
        PowerSeries.expand_mul 3 (by decide) 3 (by decide) _
      _ = _ := by rw [prime_expand, prime_expand]; ring
  rw [h9, ← h]
  ring

/-- The second prediction from the eta identity at level 4224.
The four inputs a,b,c,d are the Euler products at 1,2,11,22. -/
theorem second_display {a b c d G : PowerSeries (ZMod 3)} (ha : a ≠ 0) (hc : c ≠ 0)
    (hp : a^2 * d * expand 3 (by decide) c * G =
      b * c^2 * expand 3 (by decide) a)
    (hu : takeSection 3 0 (takeSection 3 0
      (shifted 8 (by decide) 89 (a * b * (c * d)^8))) =
        shifted 8 (by decide) 33 (2 * expand 3 (by decide) (c * d))) :
    c * d * takeSection 9 8 G = 2 * X^2 * expand 3 (by decide) (c * d) := by
  have hs (V : PowerSeries (ZMod 3)) :
      shifted 8 (by decide) 33 (2 * V) = shifted 8 (by decide) 17 (2 * X^2 * V) := by
    unfold shifted
    simp only [map_mul, map_pow, expand_X, map_ofNat]
    ring
  rw [twice_three, hs] at hu
  have h := recover (m := 8) (by decide) (by decide) hu
  rw [← clear_three ha hc hp, take_mul (by decide) (by decide)] at h
  exact h

end DissectionSeries
