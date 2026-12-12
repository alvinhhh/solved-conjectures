import WeightedScale
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace BinomialRows.Weighted

open Finset

/-- Combine the per-block multiplicities using the aggregate height bound. -/
theorem product_bound {ι : Type*} [Fintype ι] (m h : ℕ → ι → ℕ)
    (r L P a B : ℕ)
    (hm : ∀ b, b < r → ∀ i, L * m b i ≤ (Fintype.card ι * P) * 2 ^ (a * h b i))
    (hh : (∑ b ∈ range r, ∑ i, h b i) ≤ B * (Fintype.card ι * r)) :
    L ^ (Fintype.card ι * r) * (∏ b ∈ range r, ∏ i, m b i) ≤
      (Fintype.card ι * (P * 2 ^ (a * B))) ^ (Fintype.card ι * r) := by
  let F := Fintype.card ι
  calc
    _ = ∏ b ∈ range r, ∏ i, L * m b i := by
      simp only [prod_mul_distrib, prod_const, card_univ, card_range, Nat.pow_mul]
    _ ≤ ∏ b ∈ range r, ∏ i, (F * P) * (2 ^ a) ^ h b i := by
      refine prod_le_prod fun b hb => prod_le_prod fun i _ => ?_
      rw [← Nat.pow_mul]
      exact hm b (mem_range.mp hb) i
    _ = (F * P) ^ (F * r) * (2 ^ a) ^ (∑ b ∈ range r, ∑ i, h b i) := by
      simp only [prod_mul_distrib, prod_const, card_univ, card_range, prod_pow_eq_pow_sum,
        Nat.pow_mul, Nat.mul_pow, F]
    _ ≤ (F * P) ^ (F * r) * (2 ^ a) ^ (B * (F * r)) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pow_pos_iff.mpr (Or.inl (by decide))) hh)
    _ = _ := by
      rw [Nat.pow_mul (2 ^ a) B, ← Nat.mul_pow, Nat.mul_assoc F P, ← Nat.pow_mul 2 a]

end BinomialRows.Weighted
