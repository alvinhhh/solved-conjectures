import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedVariables true
set_option linter.unusedSimpArgs true
set_option linter.unusedTactic true

noncomputable section

namespace ParallelRates

theorem exp_nat_two (n : ℕ) :
    Real.exp ((n : ℝ) * Real.log 2) = (2 : ℝ) ^ n := by
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

private theorem two_pow_ge_square_add_one (n : ℕ) (hn : 5 ≤ n) :
    (n : ℝ) ^ 2 + 1 ≤ (2 : ℝ) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have hnreal : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hmul : 0 ≤ (n : ℝ) * ((n : ℝ) - 2) :=
        mul_nonneg (Nat.cast_nonneg n) (by linarith)
      simp only [Nat.cast_add, Nat.cast_one]
      calc
        ((n : ℝ) + 1) ^ 2 + 1 ≤ ((n : ℝ) ^ 2 + 1) * 2 := by
          nlinarith [hmul]
        _ ≤ (2 : ℝ) ^ n * 2 := mul_le_mul_of_nonneg_right ih (by norm_num)
        _ = (2 : ℝ) ^ (n + 1) := (pow_succ (2 : ℝ) n).symm

theorem balance (m : ℕ) (hm : 9586981 ≤ m) :
    ∃ b : ℝ, 28 ≤ b ∧ Real.exp (b * Real.log 2) = (m : ℝ) * b + 1 := by
  have hmreal : (9586981 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm5 : 5 ≤ m := le_trans (by norm_num : 5 ≤ 9586981) hm
  have h28m : (28 : ℝ) ≤ (m : ℝ) := by linarith
  let f : ℝ → ℝ := fun x => Real.exp (x * Real.log 2) - (m : ℝ) * x - 1
  have hf : ContinuousOn f (Set.Icc 28 (m : ℝ)) := by
    exact (((Real.continuous_exp.comp (continuous_id.mul continuous_const)).sub
      (continuous_const.mul continuous_id)).sub continuous_const).continuousOn
  have hleft : f 28 ≤ 0 := by
    have he := exp_nat_two 28
    norm_num at he
    dsimp [f]
    rw [he]
    linarith
  have hright : 0 ≤ f (m : ℝ) := by
    have he : (m : ℝ) ^ 2 + 1 ≤ Real.exp ((m : ℝ) * Real.log 2) := by
      rw [exp_nat_two m]
      exact two_pow_ge_square_add_one m hm5
    dsimp [f]
    nlinarith [he]
  obtain ⟨b, hb, hfb⟩ := intermediate_value_Icc h28m hf
    (show (0 : ℝ) ∈ Set.Icc (f 28) (f (m : ℝ)) from ⟨hleft, hright⟩)
  refine ⟨b, hb.1, ?_⟩
  dsimp [f] at hfb
  linarith

#print axioms exp_nat_two
#print axioms balance

end ParallelRates
