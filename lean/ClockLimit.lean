import ClockError
import ClockIdentity
import ClockMajorant

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace BernoulliClock
open Finset Filter

/-- The uniform-distribution mass minus the probability of rank k+1. -/
def delta (n : ℕ) (p : ℕ → ℝ) (k : ℕ) : ℝ := 1 / (2 * n : ℝ) - p k

theorem quantitative {n k : ℕ} (hn : 1 ≤ n) {p : ℕ → ℝ}
    (hp : Represents n (2*n-1) p) (hk : k < 2*n) :
    |2 * (n:ℝ) * Real.pi^n * delta n p k -
      (2 * Real.pi)^n * normalized n ((k:ℝ) / (2*n-1:ℝ))| ≤
      4 * Real.exp (8 * Real.pi) / n := by
  have hnm : n ≤ 2*n-1 := by omega
  have hkm : k ≤ 2*n-1 := by omega
  have hn' : (0:ℝ) < n := by positivity
  have hconv : ((2*n-1 : ℕ) : ℝ) = 2 * (n:ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*n)]
    norm_num
  have hd := deviation hnm hp hkm
  rw [hconv, sub_add_cancel] at hd
  have he := coefficient_error (by omega : 0 < 2*n-1) hnm hkm
  rw [hconv] at he
  have hstep : 2 * (n:ℝ) * Real.pi^n * delta n p k =
      (2 * Real.pi)^n * ((elevated n (2*n-1) k : ℝ) / n.factorial) := by
    unfold delta
    rw [mul_right_comm, hd, mul_pow]
    ring
  rw [hstep, ← mul_sub]
  refine he.trans ?_
  apply div_le_div₀ (by positivity) (majorant n) hn'
  have : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- The uniform limit in the one-based rank notation of Conjecture 3.6. -/
theorem uniform_limit {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ → ℝ, Represents n (2*n-1) p →
      ∀ i : ℕ, 1 ≤ i → i ≤ 2*n →
        |2 * (n:ℝ) * Real.pi^n * (1 / (2 * n : ℝ) - p (i-1)) -
          (2 * Real.pi)^n * normalized n (((i:ℝ)-1) / (2*n-1:ℝ))| < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * Real.exp (8 * Real.pi) / ε)
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  intro p hp i hi hi'
  have h := quantitative (by omega : 1 ≤ n) hp (by omega : i-1 < 2*n)
  rw [Nat.cast_sub hi, Nat.cast_one] at h
  refine lt_of_le_of_lt h ?_
  have hpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [div_lt_iff₀ hpos, mul_comm ε, ← div_lt_iff₀ hε]
  exact hN.trans_le (Nat.cast_le.mpr (by omega))

#print axioms delta
#print axioms quantitative
#print axioms uniform_limit
end BernoulliClock
