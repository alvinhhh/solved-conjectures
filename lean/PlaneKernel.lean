import PlaneBinomial
import PlaneHarmonic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A finite primitive for the cubic kernel, including both endpoint estimates. -/

noncomputable section
namespace SteinerTime
open Finset

/-- For an early time, absorb the entire degree into the exponential budget. -/
theorem kernel_early (n h : ℕ) (t r : ℝ) (ht : 0 ≤ t) (hr : 0 < r)
    (hl : 5 * Real.log r ≤ (n:ℝ) * Real.exp (-t)) :
    kernel n h t ≤ 5^h * (h.factorial : ℝ) * Real.exp h / r^4 := by
  let x := Real.exp (-t)
  let y := (n:ℝ) * x
  have hx : x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hy : 0 ≤ y := mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  have hp : y^h ≤ 5^h * (h.factorial : ℝ) * Real.exp (y/5) := by
    have hf : 0 < (h.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos h
    have hs := (div_le_iff₀ hf).mp
      (Real.pow_div_factorial_le_exp (y/5) (show 0 ≤ y/5 by positivity) h)
    calc
      _ = 5^h * (y/5)^h := by rw [← mul_pow, mul_div_cancel₀ _ (by norm_num : (5:ℝ) ≠ 0)]
      _ ≤ 5^h * (Real.exp (y/5) * (h.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring
  have he : Real.exp (y/5) * Real.exp (-y + h*x) * r^4 ≤ Real.exp h := by
    have hr' : r^4 = Real.exp (4 * Real.log r) := by
      simpa only [Real.exp_log hr, Nat.cast_ofNat] using (Real.exp_nat_mul (Real.log r) 4).symm
    rw [hr', ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp_of_le
    have hx' := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) h)
    change 5 * Real.log r ≤ y at hl
    linarith only [hx', hl]
  refine (kernel_suppression n h t ht).trans ((le_div_iff₀ (by positivity : 0 < r^4)).mpr ?_)
  change y^h * Real.exp (-y + h*x) * r^4 ≤ _
  calc
    _ ≤ 5^h * (h.factorial : ℝ) * Real.exp (y/5) * Real.exp (-y + h*x) * r^4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by positivity)) (by positivity)
    _ = 5^h * (h.factorial : ℝ) * (Real.exp (y/5) * Real.exp (-y+h*x) * r^4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

def primitive (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Icc 1 n, (-1:ℝ)^(k+1) * (n.choose k : ℝ) * (k.choose 3 : ℝ) *
    Real.exp (-(k:ℝ) * t) * (t^2 / k + 2*t / (k:ℝ)^2 + 2 / (k:ℝ)^3)

theorem primitive_initial (n : ℕ) (hn : 0 < n) : 3 * primitive n 0 = center n := by
  rw [← harmonic_identity n hn, primitive, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_zero, Real.exp_zero]
  ring

private theorem deriv_term (k c t : ℝ) (hk : 0 < k) :
    HasDerivAt (fun u => c * Real.exp (-k * u) * (u^2/k + 2*u/k^2 + 2/k^3))
      (-(t^2) * (c * Real.exp (-k * t))) t := by
  have he : HasDerivAt (fun u => c * Real.exp (-k * u))
      (c * (Real.exp (-k*t) * (-k))) t := by
    simpa using (((hasDerivAt_id' t).const_mul (-k)).exp.const_mul c)
  have hg : HasDerivAt (fun u => u^2/k + 2*u/k^2 + 2/k^3) (2*t/k + 2/k^2) t := by
    have h := (((hasDerivAt_id' t).fun_pow 2).div_const k).add
      (((hasDerivAt_id' t).const_mul 2).div_const (k^2))
    simpa using h.add_const (2/k^3)
  rw [show -(t^2) * (c * Real.exp (-k*t)) =
      c * (Real.exp (-k*t) * (-k)) * (t^2/k + 2*t/k^2 + 2/k^3) +
      c * Real.exp (-k*t) * (2*t/k + 2/k^2) by field_simp; ring]
  exact he.mul hg

private theorem exp_factor (k : ℕ) (t : ℝ) :
    Real.exp (-(k:ℝ) * t) = Real.exp (-t)^k := by
  rw [← Real.exp_nat_mul, mul_neg, neg_mul]

theorem primitive_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (primitive n) (-t^2 * kernel n 3 t) t := by
  have hid : (∑ k ∈ Icc 1 n, (n.choose k : ℝ) * (-Real.exp (-t))^k * (k.choose 3 : ℝ)) =
      -kernel n 3 t := by
    have h := kernel_transform n 3 t
    rw [sum_range_succ', show (-1:ℝ)^3 = -1 by norm_num, neg_one_mul] at h
    rw [sum_Icc_one]
    simpa using h
  have htarget : -t^2 * kernel n 3 t =
      ∑ k ∈ Icc 1 n, t^2 * ((n.choose k : ℝ) * (-Real.exp (-t))^k * (k.choose 3 : ℝ)) := by
    rw [← mul_sum, hid, mul_neg, neg_mul]
  rw [htarget]
  unfold primitive
  refine HasDerivAt.fun_sum fun k hk => ?_
  have hpos : 0 < (k:ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
  have h := deriv_term k ((-1:ℝ)^(k+1) * (n.choose k : ℝ) * (k.choose 3 : ℝ)) t hpos
  rw [show t^2 * ((n.choose k : ℝ) * (-Real.exp (-t))^k * (k.choose 3 : ℝ)) =
      -(t^2) * ((-1:ℝ)^(k+1) * (n.choose k : ℝ) * (k.choose 3 : ℝ) *
        Real.exp (-(k:ℝ) * t)) by
      rw [exp_factor, pow_succ (-1:ℝ) k, show -Real.exp (-t) = (-1:ℝ) * Real.exp (-t) by ring, mul_pow]
      ring]
  exact h

private theorem poly_bound (k t : ℝ) (hk : 1 ≤ k) (ht : 0 ≤ t) :
    t^2/k + 2*t/k^2 + 2/k^3 ≤ 2*(1+t)^2 := by
  have h₁ := div_le_self (sq_nonneg t) hk
  have h₂ := div_le_self (show 0 ≤ 2*t by positivity) (one_le_pow₀ hk (n := 2))
  have h₃ := div_le_self (show (0:ℝ) ≤ 2 by norm_num) (one_le_pow₀ hk (n := 3))
  linarith only [h₁, h₂, h₃, ht, sq_nonneg t]

private theorem positive_transform (n : ℕ) (x : ℝ) (hx : 0 ≤ x)
    (hsmall : (n:ℝ)*x ≤ 1) :
    (∑ k ∈ range (n+1), (n.choose k : ℝ) * x^k * (k.choose 3 : ℝ)) ≤
      ((n:ℝ)*x)^3 * 3 := by
  have hb : (n.choose 3 : ℝ) * x^3 ≤ ((n:ℝ)*x)^3 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n 3) (by positivity)
  have hpow : (1+x)^(n-3) ≤ (3:ℝ) := by
    have h₀ : 1+x ≤ Real.exp x := by linarith only [Real.add_one_le_exp x]
    refine (pow_le_pow_left₀ (by positivity) h₀ (n-3)).trans ?_
    rw [← Real.exp_nat_mul]
    have hle : ((n-3 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 3
    exact (Real.exp_le_exp_of_le
      ((mul_le_mul_of_nonneg_right hle hx).trans hsmall)).trans Real.exp_one_lt_three.le
  rw [choose_transform]
  exact mul_le_mul hb hpow (by positivity) (by positivity)

theorem primitive_bound (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (hsmall : (n:ℝ) * Real.exp (-t) ≤ 1) :
    |primitive n t| ≤ 20 * (1+t)^2 * ((n:ℝ) * Real.exp (-t))^3 := by
  let x := Real.exp (-t)
  let g (k : ℕ) := (n.choose k : ℝ) * x^k * (k.choose 3 : ℝ)
  have hx : 0 < x := Real.exp_pos _
  have hs : (∑ k ∈ Icc 1 n, g k) ≤ ((n:ℝ)*x)^3 * 3 := by
    refine le_trans ?_ (positive_transform n x hx.le hsmall)
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => by positivity)
    exact fun k hk => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hk).2)
  unfold primitive
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ Icc 1 n, g k * (2*(1+t)^2) := by
      refine sum_le_sum fun k hk => ?_
      have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
      rw [exp_factor]
      simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast,
        abs_of_pos (Real.exp_pos (-t))]
      rw [abs_of_nonneg (by positivity :
        0 ≤ t^2/(k:ℝ) + 2*t/(k:ℝ)^2 + 2/(k:ℝ)^3)]
      unfold g x
      rw [mul_right_comm _ (Real.exp (-t)^k) (k.choose 3 : ℝ)]
      exact mul_le_mul_of_nonneg_left (poly_bound k t hk' ht) (by positivity)
    _ ≤ ((n:ℝ)*x)^3 * 3 * (2*(1+t)^2) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hs (by positivity)
    _ ≤ 20 * (1+t)^2 * ((n:ℝ) * Real.exp (-t))^3 := by
      change _ ≤ 20 * (1+t)^2 * ((n:ℝ) * x)^3
      linarith only [show 0 ≤ (1+t)^2 * ((n:ℝ)*x)^3 by positivity]

theorem primitive_spec (n : ℕ) (hn : 3 ≤ n) :
    3 * primitive n 0 = center n ∧
    (∀ t : ℝ, HasDerivAt (primitive n) (-t^2 * kernel n 3 t) t) ∧
    (∀ t : ℝ, 0 ≤ t → (n:ℝ) * Real.exp (-t) ≤ 1 →
      |primitive n t| ≤ 20 * (1+t)^2 * ((n:ℝ) * Real.exp (-t))^3) :=
  ⟨primitive_initial n (by omega), primitive_deriv n, primitive_bound n⟩

end SteinerTime

#print axioms SteinerTime.kernel_early
#print axioms SteinerTime.primitive_initial
#print axioms SteinerTime.primitive_deriv
#print axioms SteinerTime.primitive_bound
#print axioms SteinerTime.primitive_spec
