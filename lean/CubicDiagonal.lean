import CubicBasic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace BinomialRows.Cubic

open Finset

private theorem quadratic_min {d a p q : ℤ} (hd : 0 < d)
    (hlo : d * p ≤ a) (hhi : a < d * (p + 1)) :
    d * p ^ 2 + (d - 1 - 2 * a) * p ≤
        d * q ^ 2 + (d - 1 - 2 * a) * q ∧
      (d * p ^ 2 + (d - 1 - 2 * a) * p =
        d * q ^ 2 + (d - 1 - 2 * a) * q → p = q) := by
  rcases lt_trichotomy p q with hpq | hpq | hqp
  · have hu : a ≤ d * (p + 1) - 1 := by omega
    have hk : 0 ≤ q - p - 1 := by omega
    have hb : 0 < d * (q + p + 1) - 1 - 2 * a := by
      nlinarith [mul_nonneg hd.le hk]
    have hg := mul_pos (sub_pos.mpr hpq) hb
    have hc : d * p ^ 2 + (d - 1 - 2 * a) * p <
        d * q ^ 2 + (d - 1 - 2 * a) * q := by
      nlinarith only [hg]
    exact ⟨hc.le, fun he => False.elim (hc.ne he)⟩
  · subst q
    exact ⟨le_rfl, fun _ => rfl⟩
  · have hk : 0 ≤ p - q - 1 := by omega
    have hb : d * (q + p + 1) - 1 - 2 * a < 0 := by
      nlinarith [mul_nonneg hd.le hk]
    have hg := mul_pos_of_neg_of_neg (sub_neg.mpr hqp) hb
    have hc : d * p ^ 2 + (d - 1 - 2 * a) * p <
        d * q ^ 2 + (d - 1 - 2 * a) * q := by
      nlinarith only [hg]
    exact ⟨hc.le, fun he => False.elim (hc.ne he)⟩

private def cost (d s t : ℤ) (i x : ℕ) : ℤ :=
  d * (x : ℤ) ^ 2 + (d - 1 - 2 * (s * (i : ℤ) + t)) * (x : ℤ)

private theorem sum_cost (r : ℕ) (P : ℕ → ℕ) (d s t : ℤ) :
    (∑ i ∈ range r, cost d s t i (P i)) =
      d * (∑ i ∈ range r, (P i : ℤ) ^ 2) +
        (d - 1 - 2 * t) * (∑ i ∈ range r, (P i : ℤ)) -
        (2 * s) * (∑ i ∈ range r, (i : ℤ) * (P i : ℤ)) := by
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  unfold cost
  ring

theorem diagonal {r : ℕ} {P Q : ℕ → ℕ} {s t d : ℤ} (hd : 0 < d)
    (hr : ∀ i, i < r → d * (P i : ℤ) ≤ s * (i : ℤ) + t ∧
      s * (i : ℤ) + t < d * ((P i : ℤ) + 1))
    (hm : Moments r P Q) : ∀ i, i < r → P i = Q i := by
  rcases hm with ⟨h₀, h₁, h₂⟩
  have hm₀ : (∑ i ∈ range r, (P i : ℤ)) =
      ∑ i ∈ range r, (Q i : ℤ) := by exact_mod_cast h₀
  have hm₁ : (∑ i ∈ range r, (i : ℤ) * (P i : ℤ)) =
      ∑ i ∈ range r, (i : ℤ) * (Q i : ℤ) := by exact_mod_cast h₁
  have hm₂ : (∑ i ∈ range r, (P i : ℤ) ^ 2) =
      ∑ i ∈ range r, (Q i : ℤ) ^ 2 := by exact_mod_cast h₂
  have htotal : (∑ i ∈ range r, cost d s t i (P i)) =
      ∑ i ∈ range r, cost d s t i (Q i) := by
    rw [sum_cost, sum_cost, hm₀, hm₁, hm₂]
  have hmin (i : ℕ) (hi : i ∈ range r) :
      cost d s t i (P i) ≤ cost d s t i (Q i) ∧
        (cost d s t i (P i) = cost d s t i (Q i) →
          (P i : ℤ) = (Q i : ℤ)) := by
    exact quadratic_min hd (hr i (mem_range.mp hi)).1 (hr i (mem_range.mp hi)).2
  have heq := (sum_eq_sum_iff_of_le fun i hi => (hmin i hi).1).mp htotal
  intro i hi
  exact_mod_cast (hmin i (mem_range.mpr hi)).2 (heq i (mem_range.mpr hi))

end BinomialRows.Cubic
