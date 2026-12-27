import PsiAlgebra
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The integer exponent calculation and the monomial formula (3). -/

namespace PsiTower

open Finset

def weight (a : ℕ → ℤ) (j : ℕ) : ℤ :=
  ∑ i ∈ range (j + 1), (2 : ℤ) ^ i * a i

def signedWeight (a : ℕ → ℤ) (j : ℕ) : ℤ :=
  (-1 : ℤ) ^ (j + 1) * weight a j

def digit (a : ℕ → ℤ) (j : ℕ) : ℕ := (signedWeight a j % 3).toNat

def flux (b : ℕ → ℕ) (j : ℕ) : ℤ :=
  (if j = 0 then 0 else 2 * (b (j - 1) : ℤ)) - (b j : ℤ)

def rootExponent (a : ℕ → ℤ) (j : ℕ) : ℤ :=
  (a j + flux (digit a) j * 8) / 3

theorem digit_lt (a : ℕ → ℤ) (j : ℕ) : digit a j < 3 := by
  unfold digit
  omega

theorem digit_last {a : ℕ → ℤ} {n : ℕ} (h : 3 ∣ weight a n) : digit a n = 0 := by
  have hs : 3 ∣ signedWeight a n := dvd_mul_of_dvd_right h _
  unfold digit
  rw [Int.emod_eq_zero_of_dvd hs]
  rfl

theorem sign_two (j : ℕ) : ∃ k : ℤ, (-1 : ℤ) ^ j * 2 ^ j = 1 + 3 * k := by
  induction j with
  | zero => exact ⟨0, by ring⟩
  | succ j ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨-1 - 2 * k, ?_⟩
    calc
      _ = -2 * ((-1 : ℤ) ^ j * 2 ^ j) := by ring
      _ = _ := by rw [hk]; ring

theorem signed_succ (a : ℕ → ℤ) (j : ℕ) :
    ∃ t : ℤ, signedWeight a (j + 1) = -signedWeight a j - a (j + 1) + 3 * t := by
  obtain ⟨k, hk⟩ := sign_two (j + 1)
  refine ⟨-k * a (j + 1), ?_⟩
  have hw : weight a (j + 1) = weight a j + 2 ^ (j + 1) * a (j + 1) :=
    sum_range_succ _ _
  calc
    _ = -signedWeight a j - ((-1 : ℤ) ^ (j + 1) * 2 ^ (j + 1)) * a (j + 1) := by
      unfold signedWeight
      rw [hw]
      ring
    _ = _ := by rw [hk]; ring

theorem flux_succ (b : ℕ → ℕ) (j : ℕ) :
    flux b (j + 1) = 2 * (b j : ℤ) - (b (j + 1) : ℤ) := by
  simp [flux]

theorem triple_exponent (a : ℕ → ℤ) (j : ℕ) :
    rootExponent a j * 3 = a j + flux (digit a) j * 8 := by
  unfold rootExponent
  cases j with
  | zero =>
    have h : signedWeight a 0 = -a 0 := by simp [signedWeight, weight]
    have hflux : flux (digit a) 0 = -(digit a 0 : ℤ) := by simp [flux]
    have hcast : (digit a 0 : ℤ) = signedWeight a 0 % 3 :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (3 : ℤ) ≠ 0))
    rw [hflux, hcast, h]
    omega
  | succ j =>
    obtain ⟨t, ht⟩ := signed_succ a j
    rw [flux_succ]
    unfold digit
    omega

variable {K : Type*} [Field K]

def monomial (e : ℕ → K) (a : ℕ → ℤ) (n : ℕ) : K :=
  ∏ j ∈ range (n + 1), e j ^ a j

theorem scale_zpow (x : K) (a : ℤ) (m : ℕ) :
    x ^ (a * (m : ℤ)) = (x ^ a) ^ m := by
  rw [zpow_mul, zpow_natCast]

theorem cancel_digit {x : K} (hx : x ≠ 0) (t : ℤ) (m : ℕ) :
    x ^ (t - (m : ℤ)) * x ^ m = x ^ t := by
  calc
    _ = x ^ (t - (m : ℤ)) * x ^ (m : ℤ) := by rw [zpow_natCast]
    _ = x ^ t := by rw [← zpow_add₀ hx, sub_add_cancel]

/-- At the upper boundary the last denominator has yet to be cancelled. -/
theorem flux_product (e : ℕ → K) (b : ℕ → ℕ) (n : ℕ)
    (he : ∀ j ≤ n, e j ≠ 0) :
    monomial e (flux b) n * e n ^ b n =
      ∏ j ∈ range n, X (e j) (e (j + 1)) ^ b j := by
  induction n with
  | zero =>
    simpa [monomial, flux] using cancel_digit (he 0 le_rfl) 0 (b 0)
  | succ n ih =>
    have hn : ∀ j ≤ n, e j ≠ 0 := fun j hj => he j (Nat.le_succ_of_le hj)
    have hstep : e (n + 1) ^ flux b (n + 1) * e (n + 1) ^ b (n + 1) =
        (e (n + 1) ^ 2) ^ b n := by
      rw [flux_succ, cancel_digit (he (n + 1) le_rfl)]
      have hc : 2 * (b n : ℤ) = ↑(2 * b n : ℕ) := by simp
      rw [hc, zpow_natCast, pow_mul]
    have hmon : monomial e (flux b) (n + 1) =
        monomial e (flux b) n * e (n + 1) ^ flux b (n + 1) :=
      prod_range_succ _ _
    rw [hmon, mul_assoc, hstep, prod_range_succ, ← ih hn, mul_assoc, ← mul_pow,
      mul_comm (e n), X_mul (hn n le_rfl)]

theorem flux_monomial (e : ℕ → K) (a : ℕ → ℤ) (n : ℕ)
    (he : ∀ j ≤ n, e j ≠ 0) (hw : 3 ∣ weight a n) :
    monomial e (flux (digit a)) n =
      ∏ j ∈ range n, X (e j) (e (j + 1)) ^ digit a j := by
  have h := flux_product e (digit a) n he
  rw [digit_last hw, pow_zero, mul_one] at h
  exact h

theorem exponent_monomial (e : ℕ → K) (a : ℕ → ℤ) (n : ℕ)
    (he : ∀ j ≤ n, e j ≠ 0) :
    monomial e (rootExponent a) n ^ 3 =
      monomial e a n * monomial e (flux (digit a)) n ^ 8 := by
  unfold monomial
  rw [← prod_pow, ← prod_pow, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  have hexp : rootExponent a j * (↑(3 : ℕ) : ℤ) =
      a j + flux (digit a) j * (↑(8 : ℕ) : ℤ) := triple_exponent a j
  rw [← scale_zpow, hexp, zpow_add₀ (he j (Nat.le_of_lt_succ (mem_range.mp hj))),
    scale_zpow]

def correction (e : ℕ → K) (a : ℕ → ℤ) (n : ℕ) : K :=
  ∏ j ∈ range n, (1 + Z (e j) / Z (e (j + 1))) ^ digit a j

variable [CharP K 3]

theorem correction_cube (e : ℕ → K) (a : ℕ → ℤ) (n : ℕ)
    (he : ∀ j ≤ n, e j ≠ 0) (hd : ∀ j < n, Dissection (e j) (e (j + 1))) :
    (∏ j ∈ range n, X (e j) (e (j + 1)) ^ digit a j) ^ 8 *
      correction e a n ^ 3 = 1 := by
  unfold correction
  rw [← prod_pow, ← prod_pow, ← prod_mul_distrib]
  apply prod_eq_one
  intro j hj
  have hjn := mem_range.mp hj
  have h₀ := he j (Nat.le_of_lt hjn)
  have h₁ := he (j + 1) hjn
  have hlocal : X (e j) (e (j + 1)) ^ 8 * (1 + Z (e j) / Z (e (j + 1))) ^ 3 = 1 := by
    apply mul_left_cancel₀ (X_ne_zero h₀ h₁)
    rw [← mul_assoc, ← pow_succ', mul_one]
    exact local_cube h₀ h₁ (hd j hjn)
  have swap (x : K) (m r : ℕ) : (x ^ m) ^ r = (x ^ r) ^ m := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
  rw [swap _ (digit a j) 8, swap _ (digit a j) 3, ← mul_pow, hlocal, one_pow]

/-- Formula (3) for any length. The vector in the application ends at n = 6. -/
theorem monomial_cube (e : ℕ → K) (a : ℕ → ℤ) (n : ℕ)
    (he : ∀ j ≤ n, e j ≠ 0) (hd : ∀ j < n, Dissection (e j) (e (j + 1)))
    (hw : 3 ∣ weight a n) :
    (monomial e (rootExponent a) n * correction e a n) ^ 3 = monomial e a n := by
  rw [mul_pow, exponent_monomial e a n he, flux_monomial e a n he hw, mul_assoc,
    correction_cube e a n he hd, mul_one]

theorem monomial_root {e : ℕ → K} {a : ℕ → ℤ} {n : ℕ} {r : K}
    (he : ∀ j ≤ n, e j ≠ 0) (hd : ∀ j < n, Dissection (e j) (e (j + 1)))
    (hw : 3 ∣ weight a n) (hr : r ^ 3 = monomial e a n) :
    r = monomial e (rootExponent a) n * correction e a n :=
  cube_injective (hr.trans (monomial_cube e a n he hd hw).symm)

end PsiTower
