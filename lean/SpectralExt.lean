import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Finite counts for the clique–path–biclique family

The parameters are the order `n`, the number `m` of vertices outside the biclique,
and the number `l` of internal path vertices. The results take numerical estimates
as hypotheses. The order interval can be a single dyadic block.
-/

namespace ExtremalPair
open Finset

private theorem scaled_error {ε d : ℝ} {N x y : ℕ} (hε : 0 ≤ ε)
    (hd : ε * (N : ℝ) ^ 2 < d) (hx : x ≤ N) (hy : y ≤ N) :
    ε * x * y < d := by
  rw [mul_assoc]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hε) hd
  rw [sq]
  exact mul_le_mul (by exact_mod_cast hx) (by exact_mod_cast hy) (by positivity) (by positivity)

private theorem ordered_slope {x y p q N D : ℕ} {u v ε : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hX : x ≤ N) (hY : y ≤ N)
    (hε : 0 ≤ ε) (hd : ε * (N : ℝ) ^ 2 < D) (hxy : x + D ≤ y)
    (h1 : u + 2 * (p : ℝ) / x ≤ v + 2 * (q : ℝ) / x + ε)
    (h2 : v + 2 * (q : ℝ) / y ≤ u + 2 * (p : ℝ) / y + ε) :
    p ≤ q := by
  by_contra! hp
  have hgap : (q : ℝ) + 1 ≤ p := by exact_mod_cast hp
  have hsep : (x : ℝ) + D ≤ y := by exact_mod_cast hxy
  have herr := scaled_error hε hd hX hY
  have hsum : 2 * (p : ℝ) / x + 2 * q / y ≤ 2 * q / x + 2 * p / y + 2 * ε := by
    linarith
  field_simp at hsum
  have hprod := mul_le_mul_of_nonneg_right hgap (show 0 ≤ (y : ℝ) - x by linarith)
  linarith

private theorem no_collision {x y p q i j D : ℕ}
    (hxy : x < y) (hp : p % 2 = x % 2) (hq : q % 2 = y % 2)
    (hi : i < 2) (hodd : D % 2 = 1) (hmono : x + D ≤ y → p ≤ q)
    (heq : x + D * (p + i) = y + D * (q + j)) : False := by
  have hlt : q + j < p + i := by
    by_contra! h
    have := Nat.mul_le_mul_left D h
    omega
  have hstep := Nat.mul_le_mul_left D (show q + j + 1 ≤ p + i from hlt)
  rw [Nat.mul_add, Nat.mul_one] at hstep
  have hle := hmono (by omega)
  have he : p + i = q + j + 1 := by omega
  rw [he, Nat.mul_add, Nat.mul_one] at heq
  omega

/-- Count orders where parity-compatible slopes are approximately optimal
against every other chosen slope. The tolerance is uniform on the block. -/
theorem sum_count
    (s : Finset ℕ) (m : ℕ → ℕ) (g : ℕ → ℝ) (L N M D : ℕ) (ε : ℝ)
    (hε : 0 ≤ ε) (hd : ε * (N : ℝ) ^ 2 < D) (hodd : D % 2 = 1)
    (hb : ∀ n ∈ s, 0 < n ∧ L ≤ n ∧ n ≤ N ∧ m n ≤ M ∧ m n % 2 = n % 2)
    (hc : ∀ n ∈ s, ∀ j ∈ s,
      g (m n) + 2 * (m n : ℝ) / n ≤ g (m j) + 2 * (m j : ℝ) / n + ε) :
    2 * s.card ≤ (N + 1 - L) + D * (M + 1) := by
  have hD : 0 < D := by omega
  have sep (x y i j : ℕ) (hx : x ∈ s) (hy : y ∈ s) (hi : i < 2) (hxy : x < y)
      (heq : x + D * (m x + i) = y + D * (m y + j)) : False := by
    obtain ⟨hx0, -, hxN, -, hxp⟩ := hb x hx
    obtain ⟨hy0, -, hyN, -, hyp⟩ := hb y hy
    exact no_collision hxy hxp hyp hi hodd
      (fun h => ordered_slope hx0 hy0 hxN hyN hε hd h (hc x hx y hy) (hc y hy x hx)) heq
  have hcard : (s ×ˢ range 2).card ≤ (Icc L (N + D * (M + 1))).card := by
    refine card_le_card_of_injOn (fun z => z.1 + D * (m z.1 + z.2)) ?_ ?_
    · rintro ⟨x,i⟩ h
      obtain ⟨hx, hi⟩ := mem_product.mp h
      obtain ⟨-, hxL, hxN, hxM, -⟩ := hb x hx
      have hi2 := mem_range.mp hi
      exact mem_Icc.mpr ⟨by dsimp; omega,
        Nat.add_le_add hxN (Nat.mul_le_mul_left D (by dsimp; omega))⟩
    · rintro ⟨x,i⟩ h ⟨y,j⟩ k heq
      obtain ⟨hx, hi⟩ := mem_product.mp h
      obtain ⟨hy, hj⟩ := mem_product.mp k
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · exact (sep x y i j hx hy (mem_range.mp hi) hlt heq).elim
      · have he := Nat.eq_of_mul_eq_mul_left hD (Nat.add_left_cancel heq)
        exact Prod.ext rfl (Nat.add_left_cancel he)
      · exact (sep y x j i hy hx (mem_range.mp hj) hgt heq.symm).elim
  rw [card_product, card_range, Nat.card_Icc] at hcard
  omega


private theorem close_orders {x y a m N D : ℕ} {u ε : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hX : x ≤ N) (hY : y ≤ N)
    (ham : a ≤ m) (hε : 0 ≤ ε)
    (hd : ε * (N : ℝ) ^ 2 < (a : ℝ) * D)
    (h1 : |2 * (m : ℝ) / x - u| ≤ ε)
    (h2 : |2 * (m : ℝ) / y - u| ≤ ε) : y < x + D := by
  by_contra! h
  have hsep : (x : ℝ) + D ≤ y := by exact_mod_cast h
  have hdom : (a : ℝ) ≤ m := by exact_mod_cast ham
  have hprod : (a : ℝ) * D ≤ m * ((y : ℝ) - x) :=
    mul_le_mul hdom (by linarith) (by positivity) (by positivity)
  have hsum : 2 * (m : ℝ) / x ≤ 2 * (m : ℝ) / y + 2 * ε := by
    linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]
  field_simp at hsum
  linarith [scaled_error hε hd hX hY]

private theorem path_length {l m M R : ℕ} {E : ℝ}
    (hl : l ≤ m) (hm : 0 < m) (hM : m ≤ M)
    (hE : 0 ≤ E) (hR : E * M ≤ (R : ℝ) ^ 2)
    (hc : 4 * (m : ℝ) ^ 3 ≤ 27 * l * ((m : ℝ) - l) ^ 2 + E * (m : ℝ) ^ 2) :
    m ≤ 3 * l + R ∧ 3 * l ≤ m + R := by
  have hle : (l : ℝ) ≤ m := by exact_mod_cast hl
  have hrad : E * m ≤ (R : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hM) hE).trans hR
  have hs : (3 * (l : ℝ) - m) ^ 2 ≤ (R : ℝ) ^ 2 := by
    apply le_of_mul_le_mul_right _ (show 0 < (m : ℝ) by positivity)
    calc
      _ ≤ (3 * (l : ℝ) - m) ^ 2 * (4 * m - 3 * l) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = 4 * (m : ℝ) ^ 3 - 27 * l * ((m : ℝ) - l) ^ 2 := by ring
      _ ≤ E * (m : ℝ) ^ 2 := by linarith
      _ = E * m * m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hrad (by positivity)
  have habs := (sq_le_sq₀ (abs_nonneg (3 * (l : ℝ) - m))
    (show 0 ≤ (R : ℝ) by positivity)).mp (by rwa [sq_abs])
  obtain ⟨hleft, hright⟩ := abs_le.mp habs
  have hreal : (m : ℝ) ≤ 3 * l + R ∧ 3 * (l : ℝ) ≤ m + R := ⟨by linarith, by linarith⟩
  exact_mod_cast hreal

private theorem recover_order {x y D : ℕ} (hmod : x % D = y % D)
    (hxy : x < y + D) (hyx : y < x + D) : x = y := by
  have hx := Nat.mod_add_div x D
  have hy := Nat.mod_add_div y D
  rcases lt_trichotomy (x / D) (y / D) with h | h | h
  · have gap := Nat.mul_le_mul_left D (show x / D + 1 ≤ y / D from h)
    rw [Nat.mul_add, Nat.mul_one] at gap
    omega
  · rw [h] at hx
    omega
  · have gap := Nat.mul_le_mul_left D (show y / D + 1 ≤ x / D from h)
    rw [Nat.mul_add, Nat.mul_one] at gap
    omega

/-- Count possible orders given the balance estimate and the cubic estimate.
The value indexed by `(m,l)` is independent of the remaining biclique size. -/
theorem maximum_count
    (s : Finset ℕ) (m l : ℕ → ℕ) (Λ : ℕ → ℕ → ℝ) (N a M R D : ℕ) (ε E : ℝ)
    (ha : 0 < a) (hε : 0 ≤ ε) (hd : ε * (N : ℝ) ^ 2 < (a : ℝ) * D)
    (hE : 0 ≤ E) (hR : E * M ≤ (R : ℝ) ^ 2)
    (hb : ∀ n ∈ s, 0 < n ∧ n ≤ N ∧ a ≤ m n ∧ m n ≤ M ∧ l n ≤ m n)
    (hc : ∀ n ∈ s, |2 * (m n : ℝ) / n - Λ (m n) (l n)| ≤ ε)
    (hp : ∀ n ∈ s, 4 * (m n : ℝ) ^ 3 ≤
      27 * l n * ((m n : ℝ) - l n) ^ 2 + E * (m n : ℝ) ^ 2) :
    s.card ≤ M * (2 * R + 1) * D := by
  have hD : 0 < D := by
    by_contra! h
    rw [show D = 0 by omega, Nat.cast_zero, mul_zero] at hd
    exact (not_lt_of_ge (by positivity)) hd
  have hpath (n : ℕ) (hn : n ∈ s) : m n ≤ 3 * l n + R ∧ 3 * l n ≤ m n + R := by
    obtain ⟨-, -, ham, hmM, hl⟩ := hb n hn
    exact path_length hl (ha.trans_le ham) hmM hE hR (hp n hn)
  have hcard : s.card ≤ ((Icc 1 M ×ˢ range (2 * R + 1)) ×ˢ range D).card := by
    refine card_le_card_of_injOn (fun n => ((m n, 3 * l n + R - m n), n % D)) ?_ ?_
    · intro n hn
      obtain ⟨-, -, ham, hmM, -⟩ := hb n hn
      have := hpath n hn
      exact mem_product.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨ha.trans_le ham, hmM⟩,
        mem_range.mpr (by dsimp; omega)⟩, mem_range.mpr (Nat.mod_lt n hD)⟩
    · intro x hx y hy heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨⟨he, hr⟩, hmod⟩ := heq
      have hxl := hpath x hx
      have hyl := hpath y hy
      have hel : l x = l y := by omega
      obtain ⟨hx0, hxN, ham, -, -⟩ := hb x hx
      obtain ⟨hy0, hyN, -, -, -⟩ := hb y hy
      have hcY := hc y hy
      rw [← he, ← hel] at hcY
      exact recover_order hmod
        (close_orders hy0 hx0 hyN hxN ham hε hd hcY (hc x hx))
        (close_orders hx0 hy0 hxN hyN ham hε hd (hc x hx) hcY)
  simpa only [card_product, Nat.card_Icc, Nat.add_sub_cancel, card_range] using hcard

end ExtremalPair

#print axioms ExtremalPair.sum_count
#print axioms ExtremalPair.maximum_count
