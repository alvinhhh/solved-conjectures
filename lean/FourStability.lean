import FourAnswer

/-! Stability of the upper bound: the deficit `bound d - permanent A` controls
the distance `∑ x, A x * (1 - A x)` of a polystochastic array from the
zero-one arrays. -/

noncomputable section
namespace FourPerm

variable {d : ℕ} {A : X d → ℝ}

private theorem stab_split (d : ℕ) (a : ℝ) :
    score d a = 2^d * (3^d / 16 + (a-1/4) / 2 + (-1)^d * (a-1/4)^2) := by
  have h6 : (6:ℝ)^d = 2^d * 3^d := by
    rw [← mul_pow]
    norm_num
  have hn : (-2:ℝ)^d = (-1)^d * 2^d := by
    rw [← mul_pow]
    norm_num
  unfold score
  rw [h6, hn]
  ring

private theorem stab_three {d : ℕ} (hd : 3 ≤ d) : (27:ℝ) ≤ 3^d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  have hk : (1:ℝ) ≤ 3^k := one_le_pow₀ (by norm_num)
  rw [pow_add]
  linarith

/-- Even dimension: the scalar gap dominates `score d 1 * a * (1 - a)`. -/
theorem score_gap_even {a : ℝ} (he : Even d) (ha : 0 ≤ a) (hb : a ≤ 1) :
    score d 1 * (a * (1 - a)) ≤ a * score d 1 - a ^ 2 * score d a := by
  have h2 : (0:ℝ) ≤ 2^d := by positivity
  have h1 : 0 ≤ 1 - a := by linarith
  have key : a * score d 1 - a ^ 2 * score d a - score d 1 * (a * (1 - a)) =
      2^d * (a * (1 - a) * (a + a^2)) := by
    rw [stab_split d 1, stab_split d a, he.neg_one_pow]
    ring
  have := mul_nonneg h2 (mul_nonneg (mul_nonneg ha h1) (add_nonneg ha (sq_nonneg a)))
  linarith

/-- Odd dimension: the scalar gap dominates `(score d 1 - 2^d) * a * (1 - a)`. -/
theorem score_gap_odd {a : ℝ} (ho : Odd d) (ha : 0 ≤ a) (hb : a ≤ 1) :
    (score d 1 - 2^d) * (a * (1 - a)) ≤ a * score d 1 - a ^ 2 * score d a := by
  have h2 : (0:ℝ) ≤ 2^d := by positivity
  have h1 : 0 ≤ 1 - a := by linarith
  have h3 : 0 ≤ 1 + a := by linarith
  have key : a * score d 1 - a ^ 2 * score d a - (score d 1 - 2^d) * (a * (1 - a)) =
      2^d * (a * (1 - a) * ((1 - a) * (1 + a))) := by
    rw [stab_split d 1, stab_split d a, ho.neg_one_pow]
    ring
  have := mul_nonneg h2 (mul_nonneg (mul_nonneg ha h1) (mul_nonneg h1 h3))
  linarith

/-- Any uniform scalar gap constant `c` transfers to the permanent deficit. -/
theorem stability_of_gap {c : ℝ} (hd : 0 < d) (p : Poly A)
    (hc : ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      c * (a * (1 - a)) ≤ a * score d 1 - a ^ 2 * score d a) :
    c / 24 * (∑ x, A x * (1 - A x)) ≤ bound d - permanent A := by
  have h1 := ordered_le p
  have h2 : c * (∑ x, A x * (1 - A x)) ≤
      (∑ x, A x * score d 1) - ∑ x, A x ^ 2 * score d (A x) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun x _ => hc (A x) (p.1 x) (poly_le hd p x)
  rw [← score_total hd p, permanent]
  linarith

/-- Sharpened stability in even dimension, with constant `score d 1 / 24`. -/
theorem stability_even (he : Even d) (hd : 0 < d) (p : Poly A) :
    score d 1 / 24 * (∑ x, A x * (1 - A x)) ≤ bound d - permanent A :=
  stability_of_gap hd p fun _ ha hb => score_gap_even he ha hb

/-- Sharpened stability in odd dimension, with constant `(score d 1 - 2^d) / 24`. -/
theorem stability_odd (ho : Odd d) (p : Poly A) :
    (score d 1 - 2^d) / 24 * (∑ x, A x * (1 - A x)) ≤ bound d - permanent A :=
  stability_of_gap ho.pos p fun _ ha hb => score_gap_odd ho ha hb

/-- Stability of the maximum: the deficit is at least `2^d / 48` times the
total fractionality `∑ x, A x * (1 - A x)`. -/
theorem stability (hd : 2 ≤ d) (p : Poly A) :
    (2:ℝ)^d / 48 * (∑ x, A x * (1 - A x)) ≤ bound d - permanent A := by
  have hd0 : 0 < d := by omega
  have h2 : (0:ℝ) ≤ 2^d := by positivity
  have hS : 0 ≤ ∑ x, A x * (1 - A x) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (p.1 x) (sub_nonneg.mpr (poly_le hd0 p x))
  rcases Nat.even_or_odd d with he | ho
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ hS) (stability_even he hd0 p)
    rw [stab_split d 1, he.neg_one_pow]
    have h3 : (1:ℝ) ≤ 3^d := one_le_pow₀ (by norm_num)
    have := mul_nonneg h2 (by linarith : (0:ℝ) ≤ 3^d + 7)
    linarith
  · have hd3 : 3 ≤ d := by
      rcases Nat.lt_or_ge 2 d with h | h
      · exact h
      · have : d = 2 := le_antisymm h hd
        subst this
        exact absurd ho (by decide)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hS) (stability_odd ho p)
    rw [stab_split d 1, ho.neg_one_pow]
    have h3 := stab_three hd3
    have := mul_nonneg h2 (by linarith : (0:ℝ) ≤ 3^d - 27)
    linarith

end FourPerm

#print axioms FourPerm.score_gap_even
#print axioms FourPerm.score_gap_odd
#print axioms FourPerm.stability_of_gap
#print axioms FourPerm.stability_even
#print axioms FourPerm.stability_odd
#print axioms FourPerm.stability
