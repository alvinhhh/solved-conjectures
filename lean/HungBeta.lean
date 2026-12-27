import Mathlib

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace HungBeta

open MeasureTheory

private theorem beta_integral_nat (a b : ℕ) :
    (∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b) =
      (a.factorial : ℝ) * b.factorial / ((a + b + 1).factorial : ℝ) := by
  have ha : 0 < ((a : ℂ) + 1).re := by
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
    positivity
  have hb : 0 < ((b : ℂ) + 1).re := by
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
    positivity
  have hsum : ((a : ℂ) + 1) + ((b : ℂ) + 1) =
      ((a + b + 1 : ℕ) : ℂ) + 1 := by
    push_cast
    ring
  have hbeta : Complex.betaIntegral ((a : ℂ) + 1) ((b : ℂ) + 1) =
      Complex.ofReal ((a.factorial : ℝ) * b.factorial /
        ((a + b + 1).factorial : ℝ)) := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ ha hb, hsum]
    simp only [Complex.Gamma_nat_eq_factorial, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_natCast]
  have hint : Complex.betaIntegral ((a : ℂ) + 1) ((b : ℂ) + 1) =
      Complex.ofReal (∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b) := by
    rw [Complex.betaIntegral]
    simp only [add_sub_cancel_right, Complex.cpow_natCast]
    simpa only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub,
      Complex.ofReal_one] using
      (intervalIntegral.integral_ofReal
        (a := 0) (b := 1) (μ := volume) (f := fun t : ℝ => t ^ a * (1 - t) ^ b))
  have hreal := congrArg Complex.re (hint.symm.trans hbeta)
  simpa only [Complex.ofReal_re] using hreal

def moment (i n r : ℕ) : ℝ :=
  (∫ t in (0 : ℝ)..1, t ^ (i - 1 + r) * (1 - t) ^ (n - i)) /
    (∫ t in (0 : ℝ)..1, t ^ (i - 1) * (1 - t) ^ (n - i))

#print axioms moment

theorem moment_eq_factorial {i n r : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    moment i n r =
      ((i - 1 + r).factorial : ℝ) * n.factorial /
        ((i - 1).factorial * ((n + r).factorial : ℝ)) := by
  have hsum_num : i - 1 + r + (n - i) + 1 = n + r := by omega
  have hsum_den : i - 1 + (n - i) + 1 = n := by omega
  have hfac_i : ((i - 1).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (i - 1)
  have hfac_ni : ((n - i).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (n - i)
  have hfac_nr : ((n + r).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (n + r)
  have hfac_n : (n.factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  unfold moment
  rw [beta_integral_nat, beta_integral_nat, hsum_num, hsum_den]
  field_simp [hfac_i, hfac_ni, hfac_nr, hfac_n]

#print axioms moment_eq_factorial

private theorem triangle_integral (i n r s : ℕ) (hi : 1 ≤ i) :
    (∫ t in (0 : ℝ)..1,
      ∫ u in (0 : ℝ)..t, u ^ (i - 1 + r) * t ^ s * (1 - t) ^ (n - i - 1)) =
      (∫ t in (0 : ℝ)..1, t ^ (i + (r + s)) * (1 - t) ^ (n - i - 1)) /
        ((i : ℝ) + r) := by
  have hdegree : i - 1 + r + 1 = i + r := by omega
  have hdegree_ne : i - 1 + r + 1 ≠ 0 := by omega
  have hcast : ((i - 1 + r : ℕ) : ℝ) + 1 = (i : ℝ) + r := by
    exact_mod_cast hdegree
  calc
    _ = ∫ t in (0 : ℝ)..1,
        (t ^ (i + (r + s)) * (1 - t) ^ (n - i - 1)) / ((i : ℝ) + r) := by
      apply intervalIntegral.integral_congr
      intro t _ht
      dsimp only
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
        _root_.integral_pow]
      simp only [zero_pow hdegree_ne, sub_zero]
      rw [hdegree, hcast, div_mul_eq_mul_div, div_mul_eq_mul_div,
        ← pow_add, Nat.add_assoc]
    _ = _ := intervalIntegral.integral_div _ _

def joint (i n r s : ℕ) : ℝ :=
  (∫ t in (0 : ℝ)..1,
    ∫ u in (0 : ℝ)..t, u ^ (i - 1 + r) * t ^ s * (1 - t) ^ (n - i - 1)) /
    (∫ t in (0 : ℝ)..1,
      ∫ u in (0 : ℝ)..t, u ^ (i - 1 + 0) * t ^ (0 : ℕ) * (1 - t) ^ (n - i - 1))

#print axioms joint

theorem joint_eq_moment {i n r s : ℕ} (hi : 1 ≤ i) (_hin : i < n) :
    joint i n r s = (i : ℝ) / ((i : ℝ) + r) * moment (i + 1) n (r + s) := by
  have hsub : n - (i + 1) = n - i - 1 := by omega
  unfold joint
  rw [triangle_integral i n r s hi, triangle_integral i n 0 0 hi]
  unfold moment
  simp only [Nat.cast_zero, add_zero, Nat.add_sub_cancel, hsub]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

#print axioms joint_eq_moment

end HungBeta
