import UniformFixed
import UniformStep

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace UniformRaise
open ParallelRates

theorem base : Failure 1166904 := by
  have h1 : (1:ℝ) + 1 = 2 := by norm_num
  have h2 : (1768650000:ℝ) + 1 = 1768650001 := by norm_num
  have hb : (0 : ℝ) < 1768650000 := by norm_num
  have hb' : (0 : ℝ) < 1768650001 := by norm_num
  refine ⟨rates 1166904 1 1768650000, rates 1166904 2 1768650001,
    rates_pos _ one_pos hb, rates_sorted _ (by norm_num),
    rates_pos _ zero_lt_two hb', rates_sorted _ (by norm_num),
    ?_, ?_, ?_, ?_, fixed_failure⟩
  · intro i
    unfold rates
    split
    · exact h1.symm
    · exact h2.symm
  · simpa only [h1, h2] using common_basic 1166904 1 1768650000
  · simpa only [h1, h2] using common_shift 1166904 1 1768650000
  · intro t ht
    rw [rates_density _ one_pos hb ht, rates_density _ zero_lt_two hb' ht]
    exact ⟨density_pos _ one_pos hb ht, density_pos _ zero_lt_two hb' ht⟩

/-- A common increment fails in every dimension of at least 1,166,905. -/
theorem failures (m : ℕ) (hm : 1166904 ≤ m) : Failure m := by
  induction m, hm using Nat.le_induction with
  | base => exact base
  | succ _ _ ih => exact step ih

#print axioms base
#print axioms failures
end UniformRaise
