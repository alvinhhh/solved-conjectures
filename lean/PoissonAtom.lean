import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.NormNum

namespace PoissonAtom

noncomputable def pois (m : ℝ) (i : ℕ) : ℝ :=
  Real.exp (-m) * m ^ i / (i.factorial : ℝ)

noncomputable def C (m : ℝ) (k i : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (k + 1),
    (-m) ^ (k - j) * (k.choose j : ℝ) * (i.descFactorial j : ℝ)) /
    Real.sqrt ((k.factorial : ℝ) * m ^ k)

noncomputable def D (m : ℝ) (p : ℕ → ℝ) : ℝ :=
  ∑' i, p i * Real.log (p i / pois m i)

noncomputable def coeff (m : ℝ) (k : ℕ) (p : ℕ → ℝ) : ℝ :=
  ∑' i, p i * C m k i

noncomputable def p0 (i : ℕ) : ℝ := if i = 0 then 1 else 0

/-- The atom at zero violates the proposed bound at order three and mean parameter four. -/
theorem counterexample :
    (0 : ℝ) < 4 ∧ (∀ i, 0 ≤ p0 i) ∧ HasSum p0 1 ∧
    (Function.support p0).Finite ∧ coeff 4 3 p0 < 0 ∧
    D 4 p0 < coeff 4 3 p0 ^ 2 / 2 := by
  have hc : coeff 4 3 p0 = -64 / Real.sqrt 384 := by
    rw [coeff, tsum_eq_single 0]
    · rw [show p0 0 = 1 by simp [p0], one_mul, C,
          Finset.sum_eq_single_of_mem 0 (by simp)]
      · norm_num [Nat.factorial, Nat.choose_zero_right, Nat.descFactorial_zero]
      · intro j _ hj
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.pos_of_ne_zero hj)]
        simp
    · intro i hi
      simp [p0, hi]
  have hd : D 4 p0 = 4 := by
    rw [D, tsum_eq_single 0]
    · rw [show p0 0 = 1 by simp [p0], one_mul, pois, pow_zero, mul_one,
          Nat.factorial_zero, Nat.cast_one, div_one, one_div, Real.log_inv,
          Real.log_exp, neg_neg]
    · intro i hi
      simp [p0, hi]
  refine ⟨by norm_num, ?_, hasSum_ite_eq (0 : ℕ) (1 : ℝ), ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0 <;> simp [p0, hi]
  · apply (Set.finite_singleton (0 : ℕ)).subset
    intro i hi
    by_contra h
    exact hi (show p0 i = 0 by simp [p0, show i ≠ 0 from h])
  · rw [hc]
    exact div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos_of_pos (by norm_num))
  · rw [hd, hc, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 384)]
    norm_num

end PoissonAtom
