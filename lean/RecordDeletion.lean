import RecordWeights

/-! The exact unnormalized forest recurrence. The last factor counts
trees on n+1-i specified vertices rooted at the greatest label. -/
noncomputable section
open Finset
namespace ForestPeak

theorem planted_value (r : ℕ) :
    planted (r+1) = ((r : ℝ)+1)^(r-1)/(r.factorial : ℝ) := by
  cases r with
  | zero => norm_num [planted, et]
  | succ r =>
    rw [planted, et, pow_succ, Nat.add_sub_cancel]
    field_simp

theorem labeled_base (n : ℕ) : labeled n 0 = if n = 0 then 1 else 0 := by
  cases n <;> simp [labeled, normalized, seed]

theorem labeled_empty (k : ℕ) : labeled 0 (k+1) = 0 := by
  simp [labeled, normalized_zero]

theorem deletion_term {n i : ℕ} (hi : i ≤ n) (k : ℕ) :
    (n.factorial : ℝ) * (choices (normalized k) i * planted (n+1-i)) =
    (n.choose i : ℝ)*((i : ℝ)+1)*(((n-i : ℕ) : ℝ)+1)^(n-i-1)*labeled i k := by
  have h₁ : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have h₂ : ((n-i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  rw [show n+1-i = n-i+1 by omega, planted_value, Nat.cast_choose ℝ hi, labeled,
    choices, theta]
  field_simp

theorem labeled_delete (n k : ℕ) :
    labeled (n+1) (k+1) =
      ∑ i ∈ range (n+1), (n.choose i : ℝ) * ((i : ℝ)+1) *
        (((n-i : ℕ) : ℝ)+1)^(n-i-1) * labeled i k := by
  have e := congrFun (normalized_law k) (n+1)
  rw [theta, prod_swap, prod_sum, sum_range_succ, Nat.sub_self, planted, mul_zero, add_zero] at e
  rw [labeled, Nat.factorial_succ, Nat.cast_mul, mul_comm _ (n.factorial : ℝ),
    mul_assoc, e, mul_sum]
  exact sum_congr rfl fun i hi => deletion_term (Nat.le_of_lt_succ (mem_range.mp hi)) k

end ForestPeak
