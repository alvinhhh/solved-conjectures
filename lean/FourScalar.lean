import FourBase
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Scalar estimates for the one-variable score polynomial. -/

noncomputable section
namespace FourPerm

private theorem six_pow (d : ℕ) : (6:ℝ)^d = 2^d * 3^d := by
  rw [← mul_pow]
  norm_num

private theorem neg_two_pow (d : ℕ) : (-2:ℝ)^d = (-1)^d * 2^d := by
  rw [← mul_pow]
  norm_num

private theorem score_split (d : ℕ) (a : ℝ) :
    score d a = 2^d * (3^d / 16 + (a-1/4) / 2 + (-1)^d * (a-1/4)^2) := by
  unfold score
  rw [six_pow, neg_two_pow]
  ring

private theorem three_pow_ge {d : ℕ} (hd : 3 ≤ d) : (27:ℝ) ≤ 3^d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  have hk : (1:ℝ) ≤ 3^k := one_le_pow₀ (by norm_num)
  rw [pow_add]
  linarith

/-- The gap `score d 1 - a * score d a` is positive below one. -/
private theorem gap_pos {d : ℕ} {a : ℝ} (hd : 2 ≤ d) (ha : 0 < a) (hb : a < 1) :
    0 < score d 1 - a * score d a := by
  have h2 : (0:ℝ) < 2^d := by positivity
  have h1 : 0 < 1 - a := by linarith
  have haa : a^2 < 1 := by nlinarith
  rw [score_split, score_split]
  rcases Nat.even_or_odd d with he | ho
  · rw [he.neg_one_pow]
    have h3 : (1:ℝ) ≤ 3^d := one_le_pow₀ (by norm_num)
    have hq : 0 < ((3:ℝ)^d - 1) / 16 + (1 + a + a^2) := by
      have := sq_nonneg a
      linarith
    have := mul_pos h2 (mul_pos h1 hq)
    linarith
  · rw [ho.neg_one_pow]
    have hd3 : 3 ≤ d := by
      rcases Nat.lt_or_ge 2 d with h | h
      · exact h
      · have : d = 2 := le_antisymm h hd
        subst this
        exact absurd ho (by decide)
    have h3 := three_pow_ge hd3
    have hq : 0 < ((3:ℝ)^d - 3) / 16 - a^2 := by linarith
    have := mul_pos h2 (mul_pos h1 hq)
    linarith

theorem score_strict {d : ℕ} {a : ℝ} (hd : 2 ≤ d) (ha : 0 < a) (hb : a < 1) :
    a ^ 2 * score d a < a * score d 1 := by
  have := mul_pos ha (gap_pos hd ha hb)
  linarith

theorem score_bound {d : ℕ} {a : ℝ} (hd : 2 ≤ d) (ha : 0 ≤ a) (hb : a ≤ 1) :
    a ^ 2 * score d a ≤ a * score d 1 := by
  rcases ha.eq_or_lt with h0 | h0
  · subst h0
    norm_num
  · rcases hb.eq_or_lt with h1 | h1
    · subst h1
      norm_num
    · exact (score_strict hd h0 h1).le

theorem score_formula (d : ℕ) :
    ((4 : ℝ)^d / 4) * score d 1 / 24 =
      (8:ℝ)^d * (3^d + 6 + 9 * (-1)^d) / 1536 := by
  have h8 : (8:ℝ)^d = 4^d * 2^d := by
    rw [← mul_pow]
    norm_num
  rw [score_split, h8]
  ring

end FourPerm

#print axioms FourPerm.score_strict
#print axioms FourPerm.score_bound
#print axioms FourPerm.score_formula
