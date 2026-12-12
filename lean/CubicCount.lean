import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

namespace BinomialRows.Cubic

open Finset

def slopes (B : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 B) ×ˢ (Icc 1 B)).filter fun p =>
    p.1 < p.2 ∧ p.1.Coprime p.2 ∧ B ≤ 4 * p.2

private def box (B : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 B) ×ˢ (Icc 1 B)

private lemma card_box (B : ℕ) : (box B).card = B ^ 2 := by
  simp [box, card_product, pow_two]

-- The extra term 4 B² retains the remainder of the telescoping bound
-- after clearing the denominator n.
private lemma divisor_sum (B n : ℕ) (hn : 2 ≤ n) :
    4 * n * (∑ d ∈ Icc 2 n, (B / d) ^ 2) + 4 * B ^ 2 ≤ 3 * n * B ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Icc_self, sum_singleton]
    linarith only [Nat.pow_le_pow_left (Nat.div_mul_le_self B 2) 2]
  | succ n hn ih =>
    have he : Icc 2 (n + 1) = insert (n + 1) (Icc 2 n) := by
      ext d
      simp only [mem_Icc, mem_insert]
      omega
    rw [he, sum_insert (by simp)]
    have hterm : n * (n + 1) * (B / (n + 1)) ^ 2 ≤ B ^ 2 := by
      have h := Nat.mul_le_mul_right ((B / (n + 1)) ^ 2)
        (Nat.mul_le_mul_right (n + 1) (Nat.le_succ n))
      linarith only [h, Nat.pow_le_pow_left (Nat.div_mul_le_self B (n + 1)) 2]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
    linarith only [Nat.mul_le_mul_left (n + 1) ih, hterm]

private def multiples (B d : ℕ) : Finset (ℕ × ℕ) :=
  (box (B / d)).image fun p => (p.1 * d, p.2 * d)

private def bad (B : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 2 B).biUnion (multiples B)

private lemma bad_card (B : ℕ) (hB : 4 ≤ B) : 4 * (bad B).card ≤ 3 * B ^ 2 := by
  have h : (bad B).card ≤ ∑ d ∈ Icc 2 B, (B / d) ^ 2 := by
    refine card_biUnion_le.trans (sum_le_sum fun d _ => ?_)
    exact card_image_le.trans (card_box _).le
  apply Nat.le_of_mul_le_mul_left _ (show 0 < B by omega)
  linarith only [Nat.mul_le_mul_left B h, divisor_sum B B (by omega), Nat.zero_le (B ^ 2)]

private lemma mem_bad {x y B : ℕ} (hx : x ∈ Icc 1 B) (hy : y ∈ Icc 1 B)
    (h : ¬ x.Coprime y) : (x, y) ∈ bad B := by
  obtain ⟨hx₁, hxB⟩ := mem_Icc.mp hx
  obtain ⟨hy₁, hyB⟩ := mem_Icc.mp hy
  have hg : 2 ≤ x.gcd y := by
    change x.gcd y ≠ 1 at h
    have := Nat.gcd_pos_of_pos_left y hx₁
    omega
  refine mem_biUnion.mpr ⟨x.gcd y, mem_Icc.mpr ⟨hg, (Nat.gcd_le_left y hx₁).trans hxB⟩, ?_⟩
  refine mem_image.mpr ⟨(x / x.gcd y, y / x.gcd y), mem_product.mpr ⟨?_, ?_⟩, ?_⟩
  · exact mem_Icc.mpr ⟨Nat.div_gcd_pos_of_pos_left y hx₁, Nat.div_le_div_right hxB⟩
  · exact mem_Icc.mpr ⟨Nat.div_gcd_pos_of_pos_right x hy₁, Nat.div_le_div_right hyB⟩
  · exact Prod.ext (Nat.div_mul_cancel (Nat.gcd_dvd_left x y))
      (Nat.div_mul_cancel (Nat.gcd_dvd_right x y))

private lemma box_cover (B : ℕ) (hB : 4 ≤ B) :
    box B ⊆ (bad B ∪ box (B / 4)) ∪ (slopes B ∪ (slopes B).image Prod.swap) := by
  rintro ⟨x, y⟩ hp
  obtain ⟨hx, hy⟩ := mem_product.mp hp
  simp only [mem_union]
  by_cases h : x.Coprime y
  · by_cases hs : x ≤ B / 4 ∧ y ≤ B / 4
    · exact Or.inl (Or.inr (mem_product.mpr
        ⟨mem_Icc.mpr ⟨(mem_Icc.mp hx).1, hs.1⟩, mem_Icc.mpr ⟨(mem_Icc.mp hy).1, hs.2⟩⟩))
    right
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · exact Or.inl (mem_filter.mpr ⟨hp, hxy, h, show B ≤ 4 * y by omega⟩)
    · subst y
      change x.gcd x = 1 at h
      rw [Nat.gcd_self] at h
      omega
    · right
      refine mem_image.mpr ⟨(y, x), ?_, rfl⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hy, hx⟩, hxy, h.symm, show B ≤ 4 * x by omega⟩
  · exact Or.inl (Or.inl (mem_bad hx hy h))

theorem slopes_many (B : ℕ) (hB : 4 ≤ B) : B ^ 2 ≤ 16 * (slopes B).card := by
  have h : B ^ 2 ≤ ((bad B).card + (B / 4) ^ 2) + ((slopes B).card + (slopes B).card) := by
    rw [← card_box B, ← card_box (B / 4)]
    refine (card_le_card (box_cover B hB)).trans ((card_union_le _ _).trans ?_)
    exact Nat.add_le_add (card_union_le _ _)
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  linarith only [h, bad_card B hB, Nat.pow_le_pow_left (Nat.div_mul_le_self B 4) 2,
    Nat.zero_le ((slopes B).card)]

end BinomialRows.Cubic
