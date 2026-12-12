import UniformExp
import RateDerivative
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace UniformRaise
open ParallelRates

private theorem term_bounds (k l h x : ℝ) (hk : 0 ≤ k) (hl : 1 < l)
    (hlo : l ≤ x) (hhi : x ≤ h) :
    (k / (h - 1) ≤ k / (x - 1) ∧ k / (x - 1) ≤ k / (l - 1)) ∧
    (k * l / (h - 1)^2 ≤ k * x / (x - 1)^2 ∧
      k * x / (x - 1)^2 ≤ k * h / (l - 1)^2) := by
  have hl0 : 0 < l - 1 := sub_pos.mpr hl
  have hx0 : 0 < x - 1 := lt_of_lt_of_le hl0 (sub_le_sub_right hlo 1)
  have hh0 : 0 < h - 1 := lt_of_lt_of_le hx0 (sub_le_sub_right hhi 1)
  have hx : 0 ≤ x := le_trans (by linarith : 0 ≤ l) hlo
  have hh : 0 ≤ h := hx.trans hhi
  constructor
  · exact ⟨div_le_div_of_nonneg_left hk hx0 (sub_le_sub_right hhi 1),
      div_le_div_of_nonneg_left hk hl0 (sub_le_sub_right hlo 1)⟩
  · constructor
    · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlo hk)
        (sq_nonneg (h - 1))).trans
        (div_le_div_of_nonneg_left (mul_nonneg hk hx) (sq_pos_of_pos hx0)
          (pow_le_pow_left₀ hx0.le (sub_le_sub_right hhi 1) 2))
    · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhi hk)
        (sq_nonneg (x - 1))).trans
        (div_le_div_of_nonneg_left (mul_nonneg hk hh) (sq_pos_of_pos hl0)
          (pow_le_pow_left₀ hl0.le (sub_le_sub_right hlo 1) 2))

private theorem score_upper (a b t A B : ℝ) (m : ℕ)
    (hr : 0 < rate a b m t) (hA : rate a b m t ≤ A)
    (hB : B ≤ -ratePrime a b m t) (hB0 : 0 ≤ B) :
    score a b m t ≤ A - B / A := by
  have h := (div_le_div_of_nonneg_left hB0 hr hA).trans
    (div_le_div_of_nonneg_right hB hr.le)
  unfold score
  have hn : -ratePrime a b m t / rate a b m t =
      -(ratePrime a b m t / rate a b m t) := by ring
  rw [hn] at h
  linarith

private theorem score_lower (a b t A B : ℝ) (m : ℕ)
    (hA0 : 0 < A) (hA : A ≤ rate a b m t)
    (hB : -ratePrime a b m t ≤ B) (hB0 : 0 ≤ B) :
    A - B / A ≤ score a b m t := by
  have hr : 0 < rate a b m t := hA0.trans_le hA
  have h := (div_le_div_of_nonneg_right hB hr.le).trans
    (div_le_div_of_nonneg_left hB0 hA0 hA)
  unfold score
  have hn : -ratePrime a b m t / rate a b m t =
      -(ratePrime a b m t / rate a b m t) := by ring
  rw [hn] at h
  linarith

theorem sharp_score :
    score 1 1768650000 1166904 (1 / 10^8) <
      score 2 1768650001 1166904 (1 / 10^8) := by
  have e1 := exp_one
  have e2 := exp_two
  have eb := exp_big
  have ec := exp_big_one
  have t1 := term_bounds 1 _ _ _ (by norm_num) (by norm_num) e1.1 e1.2
  have t2 := term_bounds 2 _ _ _ (by norm_num) (by norm_num) e2.1 e2.2
  have tb := term_bounds (1166904 * 1768650000) _ _ _ (by norm_num) (by norm_num) eb.1 eb.2
  have tc := term_bounds (1166904 * 1768650001) _ _ _ (by norm_num) (by norm_num) ec.1 ec.2
  have d1 := term_bounds (1^2) _ _ _ (by norm_num) (by norm_num) e1.1 e1.2
  have d2 := term_bounds (2^2) _ _ _ (by norm_num) (by norm_num) e2.1 e2.2
  have db := term_bounds (1166904 * 1768650000^2) _ _ _ (by norm_num) (by norm_num) eb.1 eb.2
  have dc := term_bounds (1166904 * 1768650001^2) _ _ _ (by norm_num) (by norm_num) ec.1 ec.2
  have hA1 : rate 1 1768650000 1166904 (1 / 10^8) ≤
      143005863960762745534 / 10^12 := by
    unfold rate
    norm_num only [one_mul, mul_one, Nat.cast_ofNat] at *
    exact (add_le_add t1.1.2 tb.1.2).trans (by norm_num)
  have hB1 : 860623237634950676223 / 10^4 ≤
      -ratePrime 1 1768650000 1166904 (1 / 10^8) := by
    have h := add_le_add d1.2.1 db.2.1
    have he : -ratePrime 1 1768650000 1166904 (1 / 10^8) =
      1^2 * Real.exp (1 / 10^8) / (Real.exp (1 / 10^8) - 1)^2 +
      (1166904 * 1768650000^2) * Real.exp (1768650000 / 10^8) /
        (Real.exp (1768650000 / 10^8) - 1)^2 := by
      unfold ratePrime
      norm_num only [one_mul, mul_one, Nat.cast_ofNat]
      ring
    rw [he]
    exact (by norm_num : (860623237634950676223 : ℝ) / 10^4 ≤ _).trans h
  have hA2 : 143005863055019740767 / 10^12 ≤
      rate 2 1768650001 1166904 (1 / 10^8) := by
    unfold rate
    norm_num only [Nat.cast_ofNat] at t2 tc ⊢
    exact (by norm_num : (143005863055019740767 : ℝ) / 1000000000000 ≤ _).trans
      (add_le_add t2.1.1 tc.1.1)
  have hB2 : -ratePrime 2 1768650001 1166904 (1 / 10^8) ≤
      860623230888835317193 / 10^4 := by
    have h := add_le_add d2.2.2 dc.2.2
    have he : -ratePrime 2 1768650001 1166904 (1 / 10^8) =
      2^2 * Real.exp (2 / 10^8) / (Real.exp (2 / 10^8) - 1)^2 +
      (1166904 * 1768650001^2) * Real.exp (1768650001 / 10^8) /
        (Real.exp (1768650001 / 10^8) - 1)^2 := by
      unfold ratePrime
      norm_num only [Nat.cast_ofNat]
      ring
    rw [he]
    exact h.trans (by norm_num)
  have hu := score_upper 1 1768650000 (1 / 10^8) _ _ 1166904
    (rate_pos _ (by norm_num) (by norm_num) (by norm_num)) hA1 hB1 (by norm_num)
  have hl := score_lower 2 1768650001 (1 / 10^8) _ _ 1166904
    (by norm_num) hA2 hB2 (by norm_num)
  exact hu.trans_lt ((by norm_num :
    (143005863960762745534 : ℝ) / 10^12 -
      (860623237634950676223 / 10^4) / (143005863960762745534 / 10^12) <
    143005863055019740767 / 10^12 -
      (860623230888835317193 / 10^4) / (143005863055019740767 / 10^12)).trans_le hl)

#print axioms sharp_score
end UniformRaise
