import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Kurz

/-- The probability of exactly n successes in 2n fair trials. -/
private noncomputable def b (n : ℕ) : ℝ := (n.centralBinom : ℝ) / 4 ^ n

private theorem b_pos (n : ℕ) : 0 < b n := by
  unfold b
  exact div_pos (by exact_mod_cast Nat.centralBinom_pos n) (by positivity)

private theorem recurrence (n : ℕ) :
    4 * ((n : ℝ) + 1)^2 * b (n+1)^2 = (2 * (n : ℝ) + 1)^2 * b n^2 := by
  have h : ((n : ℝ) + 1) * ((n+1).centralBinom : ℝ) =
      2 * (2 * (n : ℝ) + 1) * (n.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have he : (2 * ((n : ℝ) + 1)) * b (n+1) = (2 * (n : ℝ) + 1) * b n := by
    unfold b
    rw [pow_succ]
    field_simp
    linarith only [h]
  linarith only [congrArg (fun x : ℝ => x^2) he]

/-- Elementary central binomial bounds with denominators cleared. -/
private theorem lower (n : ℕ) (hn : 1 ≤ n) : 1 ≤ 4 * (n : ℝ) * b n^2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : Nat.centralBinom 1 = 2 := by decide
    norm_num [b, h]
  | succ n _ ih =>
    rw [Nat.cast_succ]
    have hp : 0 < (n : ℝ) + 1 := by positivity
    apply le_of_mul_le_mul_left _ hp
    linarith only [recurrence n, mul_le_mul_of_nonneg_left ih hp.le, sq_nonneg (b n)]

private theorem upper (n : ℕ) : ((n : ℝ) + 1) * b n^2 ≤ 1 := by
  induction n with
  | zero => norm_num [b]
  | succ n ih =>
    rw [Nat.cast_succ]
    have hp : 0 < 4 * ((n : ℝ) + 1)^2 := by positivity
    apply le_of_mul_le_mul_left _ hp
    have he := congrArg (fun x : ℝ => ((n : ℝ) + 2) * x) (recurrence n)
    have hi := mul_le_mul_of_nonneg_left ih hp.le
    have hs : 0 ≤ (3 * (n : ℝ) + 2) * b n^2 := by positivity
    linarith only [he, hi, hs]

private theorem ratio (k : ℕ) :
    2 * ((Nat.choose (2*k) k : ℝ) ^ 2) / (Nat.choose (2*(2*k+1)) (2*k+1) : ℝ) =
      b k^2 / (2 * b (2*k+1)) := by
  change 2 * (k.centralBinom : ℝ)^2 / ((2*k+1).centralBinom : ℝ) = _
  have hp : 0 < ((2*k+1).centralBinom : ℝ) := by
    exact_mod_cast Nat.centralBinom_pos (2*k+1)
  unfold b
  have hpow : (4 : ℝ)^(2*k+1) = (4^k)^2 * 4 := by
    rw [pow_succ, mul_comm 2 k, pow_mul]
  rw [hpow]
  field_simp
  ring

/-- An arbitrarily large class size defeats both linear estimates. -/
theorem growth (C : ℝ) (hC : 0 < C) (N : ℕ) :
    ∃ k : ℕ, N < k ∧
      (let m : ℕ := 2 * k + 1
       let d : ℝ := 2 * ((Nat.choose (2*k) k : ℝ) ^ 2) / (Nat.choose (2*m) m : ℝ) -
         1 / (2 * (m : ℝ))
       let Δ : ℝ := (2 * (m : ℝ) + 1) / (4 * (m : ℝ)^2)
       let Λ : ℝ := (2 * (m : ℝ) + 1) / (2 * (m : ℝ) - 1)
       C * Δ * Λ < d ∧ C * Δ / (1/2) < d) := by
  obtain ⟨k, hmax⟩ := exists_nat_gt (max (N : ℝ) ((12*C+2)^2))
  have hk := lt_of_le_of_lt (le_max_right _ _) hmax
  have hN : N < k := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hmax)
  have hk0 : (0 : ℝ) < k := lt_of_le_of_lt (sq_nonneg _) hk
  have hk1 : 1 ≤ k := by exact_mod_cast (show 0 < k by exact_mod_cast hk0)
  refine ⟨k, hN, ?_⟩
  let m : ℕ := 2*k+1
  have hm : (m : ℝ) = 2*(k : ℝ)+1 := by simp [m]
  have hm1 : (1 : ℝ) ≤ m := by linarith only [hm, hk0]
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le zero_lt_one hm1
  have hb := b_pos m
  have hsmall : (12*C+2) * b m < 1 := by
    have hsq : ((12*C+2) * b m)^2 < 1 := by
      rw [mul_pow]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right
        (show (12*C+2)^2 < (m : ℝ)+1 by linarith only [hk, hm, hk0])
        (pow_pos hb 2)) (upper m)
    nlinarith only [hsq, sq_nonneg ((12*C+2) * b m - 1)]
  have hlarge : 1 ≤ 2 * (m : ℝ) * b k^2 := by
    rw [hm]
    linarith only [lower k hk1, sq_nonneg (b k)]
  have hd : 3*C / m < b k^2 / (2*b m) - 1 / (2*(m : ℝ)) := by
    rw [lt_sub_iff_add_lt]
    calc
      _ = (6*C+1) / (2*(m : ℝ)) := by field_simp; ring
      _ < _ := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        linarith only [hsmall, hlarge]
  have hdlt : (2*(m : ℝ)+1) / (4*(m : ℝ)^2) ≤ 1 / (m : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hm0]
    nlinarith only [hm1, hm0.le]
  have hl : (2*(m : ℝ)+1) / (2*(m : ℝ)-1) ≤ 3 := by
    rw [div_le_iff₀ (by linarith only [hm1] : 0 < 2*(m : ℝ)-1)]
    linarith only [hm1]
  dsimp only
  rw [ratio k]
  constructor
  · refine lt_of_le_of_lt ?_ hd
    calc
      _ ≤ C * (1 / (m : ℝ)) * 3 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hdlt hC.le) hl
          (div_nonneg (by positivity) (by linarith only [hm1])) (by positivity)
      _ = _ := by ring
  · refine lt_of_le_of_lt ?_ hd
    calc
      _ ≤ C * (1 / (m : ℝ)) / (1/2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdlt hC.le) (by norm_num)
      _ = 2*C / (m : ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hC]) hm0.le

#print axioms Kurz.growth
end Kurz
