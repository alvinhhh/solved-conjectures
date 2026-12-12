import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace SketchRegion

private theorem threshold {k : ℕ} (hk : 10 ≤ k) :
    (9 / 10 : ℝ) ^ (3 * k) * (1 + 2 * (k : ℝ)) < 1 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk' : (10 : ℝ) ≤ k := by exact_mod_cast hk
    rw [Nat.mul_succ, pow_add, Nat.cast_succ, mul_assoc]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) ih
    linarith only [hk']

private theorem log_bound {L : ℝ} (hL : 5 / 2 < L) :
    1 + 3 * Real.log L ≤ 45 / 29 * L := by
  have hbase : Real.log (5 / 2) < 19 / 20 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).2
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 19 / 20) 4)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  have hpos : 0 < L := by linarith only [hL]
  have htan := Real.log_le_sub_one_of_pos (by positivity : 0 < L / (5 / 2))
  rw [Real.log_div hpos.ne' (by norm_num)] at htan
  linarith only [hbase, htan, hL]

private theorem scaled_bound {k : ℕ} {p L : ℝ} (hp : 9 / 10 < p) (hp1 : p < 1)
    (hL : 5 / 2 < L) (hdef : L = 1 / p ^ k) :
    (L ^ 2 + p ^ 4) * (1 + (k : ℝ) * (1 - p ^ 3)) ≤ 2 * p * L ^ 3 := by
  have hp0 : 0 < p := by linarith only [hp]
  have hL0 : 0 < L := by linarith only [hL]
  have hlog : (k : ℝ) * (1 - p ^ 3) ≤ 3 * Real.log L := by
    have h := Real.log_le_sub_one_of_pos (pow_pos hp0 3)
    rw [Real.log_pow] at h
    rw [hdef, Real.log_div one_ne_zero (pow_pos hp0 k).ne', Real.log_one, Real.log_pow]
    norm_num at h
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)]
  have hsquare : (5 / 2 : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hL.le 2
  have hfour : p ^ 4 ≤ 1 := pow_le_one₀ hp0.le hp1.le
  calc
    _ ≤ (L ^ 2 + p ^ 4) * (45 / 29 * L) :=
      mul_le_mul_of_nonneg_left ((add_le_add_right hlog 1).trans (log_bound hL)) (by positivity)
    _ ≤ 2 * (9 / 10) * L ^ 3 := by
      have h : (L ^ 2 + p ^ 4) * (45 / 29) ≤ 2 * (9 / 10) * L ^ 2 := by
        linarith only [hsquare, hfour]
      rw [← mul_assoc, show L ^ 3 = L ^ 2 * L by ring, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h hL0.le
    _ ≤ 2 * p * L ^ 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp.le (by norm_num)) (by positivity)

theorem large_root {k : ℕ} {p : ℝ} (hk : 10 ≤ k) (hp : 0 < p) (hp1 : p < 1)
    (hroot : p ^ (3 * k) * (1 + (k : ℝ) * (1 + p ^ 3)) = 1) :
    0 ≤ 2 * p ^ (2 * k + 1) * (1 + p ^ 3) -
      (1 + p ^ (2 * k + 4)) * (1 - p ^ 3 + 2 * p ^ (3 * k + 3)) := by
  have hlow : 9 / 10 < p := by
    by_contra! h
    have hfactor : 1 + (k : ℝ) * (1 + p ^ 3) ≤ 1 + 2 * (k : ℝ) := by
      have h3 : p ^ 3 ≤ 1 := pow_le_one₀ hp.le hp1.le
      linarith only [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) k)]
    have hlt := lt_of_le_of_lt (mul_le_mul (pow_le_pow_left₀ hp.le h (3 * k))
      hfactor (by positivity) (by positivity)) (threshold hk)
    exact (ne_of_lt hlt) hroot
  let L := 1 / p ^ k
  rw [pow_mul'] at hroot
  have hcube : L ^ 3 = 1 + (k : ℝ) * (1 + p ^ 3) := by
    dsimp [L]
    rw [div_pow, one_pow, div_eq_iff (by positivity), mul_comm]
    exact hroot.symm
  have hL : 5 / 2 < L := by
    apply lt_of_pow_lt_pow_left₀ 3 (by positivity)
    have hk' : (10 : ℝ) ≤ k := by exact_mod_cast hk
    have h3 := pow_le_pow_left₀ (by norm_num) hlow.le 3
    linarith only [hcube, h3, mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ 1 + p ^ 3)]
  have hclear : (1 + (p ^ k) ^ 2 * p ^ 4) * p ^ k * (1 + (k : ℝ) * (1 - p ^ 3)) ≤
      2 * p := by
    have hs := scaled_bound (k := k) hlow hp1 hL rfl
    dsimp [L] at hs
    field_simp at hs
    linarith only [hs]
  have hid : 1 - p ^ 3 + 2 * ((p ^ k) ^ 3 * p ^ 3) =
      (1 + (k : ℝ) * (1 - p ^ 3)) * (p ^ k) ^ 3 * (1 + p ^ 3) := by
    linarith only [congrArg (fun x : ℝ => x * (1 - p ^ 3)) hroot]
  rw [sub_nonneg, pow_add, pow_add, pow_add, pow_mul', pow_mul', pow_one, hid]
  linarith only [mul_le_mul_of_nonneg_right hclear
    (by positivity : 0 ≤ (p ^ k) ^ 2 * (1 + p ^ 3))]

end SketchRegion
