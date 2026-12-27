import HungBeta

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace HungProfile
open HungBeta

variable {d : ℕ}

/-- Quantile specified by the coefficient and degree of each monomial. -/
def quant (p : Fin d → ℝ × ℕ) (u : ℝ) : ℝ :=
  ∑ j, (p j).1 * u ^ (p j).2

def avg (p : Fin d → ℝ × ℕ) (i n : ℕ) : ℝ :=
  ∑ j, (p j).1 * moment i n (p j).2

def variance (p : Fin d → ℝ × ℕ) (i n : ℕ) : ℝ :=
  (∑ j, ∑ l, (p j).1 * (p l).1 * moment i n ((p j).2 + (p l).2)) - (avg p i n)^2

def covariance (p : Fin d → ℝ × ℕ) (i n : ℕ) : ℝ :=
  (∑ j, ∑ l, (p j).1 * (p l).1 * joint i n (p j).2 (p l).2) -
      avg p i n * avg p (i+1) n

def corr (p : Fin d → ℝ × ℕ) (i n : ℕ) : ℝ :=
  covariance p i n / Real.sqrt (variance p i n * variance p (i+1) n)

def power (r : ℕ) (_ : Fin 1) : ℝ × ℕ := (1, r)

def cubic : Fin 3 → ℝ × ℕ := ![(128,1),(-252,2),(168,3)]

theorem power_quant (r : ℕ) (u : ℝ) : quant (power r) u = u^r := by
  simp [quant, power]

theorem cubic_quant (u : ℝ) :
    quant cubic u = 22 + (2*u-1) + 21*(2*u-1)^3 := by
  norm_num [quant, Fin.sum_univ_succ, cubic]
  ring

theorem cubic_symmetric (u : ℝ) : quant cubic (1-u) = 44 - quant cubic u := by
  rw [cubic_quant, cubic_quant]
  ring

theorem cubic_strict : StrictMono (quant cubic) := by
  intro a b hab
  rw [cubic_quant, cubic_quant]
  have hc : (2*a-1)^3 ≤ (2*b-1)^3 :=
    (show Odd 3 by decide).strictMono_pow.monotone (by linarith)
  linarith

theorem power_strict {r : ℕ} (hr : 0 < r) : StrictMonoOn (quant (power r)) (Set.Icc 0 1) := by
  intro a ha b _hb hab
  rw [power_quant, power_quant]
  exact pow_lt_pow_left₀ hab ha.1 hr.ne'

private theorem eval_corr (p : Fin d → ℝ × ℕ) (i n : ℕ) (val : ℝ)
    (h : 0 < covariance p i n ∧ 0 < variance p i n ∧ 0 < variance p (i+1) n ∧
       covariance p i n ^ 2 / (variance p i n * variance p (i+1) n) = val) :
    0 < corr p i n ∧ corr p i n ^ 2 = val := by
  rcases h with ⟨hc, h₁, h₂, he⟩
  have hv := mul_pos h₁ h₂
  exact ⟨div_pos hc (Real.sqrt_pos.2 hv), by
    rw [corr, div_pow, Real.sq_sqrt hv.le, he]⟩

private theorem mom {i n r : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    moment i n r =
      ((i - 1 + r).factorial : ℝ) * n.factorial /
        ((i - 1).factorial * ((n + r).factorial : ℝ)) :=
  moment_eq_factorial hi hin

private theorem cross {i n r s : ℕ} (hi : 1 ≤ i) (hin : i < n) :
    joint i n r s =
      (i : ℝ) / ((i : ℝ) + r) * moment (i+1) n (r+s) :=
  joint_eq_moment hi hin

set_option maxHeartbeats 1800000 in
theorem square_profile :
    (0 < corr (power 2) 1 3 ∧ corr (power 2) 1 3 ^ 2 = 37/117) ∧
    (0 < corr (power 2) 2 3 ∧ corr (power 2) 2 3 ^ 2 = 12/37) := by
  constructor <;> apply eval_corr <;>
    simp only [covariance, variance, avg, Fin.sum_univ_succ, power] <;> simp (disch := omega) only [cross, mom] <;> norm_num [Nat.factorial]

set_option maxHeartbeats 3000000 in
theorem power_profile :
    (0 < corr (power 11) 1 4 ∧ corr (power 11) 1 4 ^ 2 = 115/752) ∧
    (0 < corr (power 11) 2 4 ∧ corr (power 11) 2 4 ^ 2 = 16/65) ∧
    (0 < corr (power 11) 3 4 ∧ corr (power 11) 3 4 ^ 2 = 1/4) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply eval_corr <;>
    simp only [covariance, variance, avg, Fin.sum_univ_succ, power] <;> simp (disch := omega) only [cross, mom] <;> norm_num [Nat.factorial]

set_option maxHeartbeats 4500000 in
theorem symmetric_profile :
    (0 < corr cubic 1 4 ∧ corr cubic 1 4 ^ 2 = 165/533) ∧
    (0 < corr cubic 2 4 ∧ corr cubic 2 4 ^ 2 = 43681/152100) ∧
    (0 < corr cubic 3 4 ∧ corr cubic 3 4 ^ 2 = 165/533) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply eval_corr <;>
    simp only [covariance, variance, avg, Fin.sum_univ_succ, cubic] <;> simp (disch := omega) only [cross, mom] <;> norm_num [Nat.factorial]

theorem endpoint_reversal : corr (power 2) 1 3 < corr (power 2) 2 3 := by
  obtain ⟨⟨h,a⟩,⟨k,b⟩⟩ := square_profile
  nlinarith

theorem offcenter_maximum :
    corr (power 11) 1 4 < corr (power 11) 2 4 ∧
    corr (power 11) 2 4 < corr (power 11) 3 4 := by
  obtain ⟨⟨h,a⟩,⟨k,b⟩,⟨l,c⟩⟩ := power_profile
  constructor <;> nlinarith

theorem symmetric_valley :
    corr cubic 2 4 < corr cubic 1 4 ∧ corr cubic 2 4 < corr cubic 3 4 ∧
    2 * corr cubic 2 4 < corr cubic 1 4 + corr cubic 3 4 := by
  obtain ⟨⟨h,a⟩,⟨k,b⟩,⟨l,c⟩⟩ := symmetric_profile
  have h₁ : corr cubic 2 4 < corr cubic 1 4 := by nlinarith
  have h₂ : corr cubic 2 4 < corr cubic 3 4 := by nlinarith
  exact ⟨h₁, h₂, by linarith⟩

#print axioms quant
#print axioms avg
#print axioms variance
#print axioms covariance
#print axioms corr
#print axioms power
#print axioms cubic
#print axioms power_quant
#print axioms cubic_quant
#print axioms cubic_symmetric
#print axioms cubic_strict
#print axioms power_strict
#print axioms square_profile
#print axioms power_profile
#print axioms symmetric_profile
#print axioms endpoint_reversal
#print axioms offcenter_maximum
#print axioms symmetric_valley

end HungProfile
