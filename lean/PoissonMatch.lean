import PoissonAtom
import PoissonLarge
import Mathlib.Tactic.SplitIfs

namespace PoissonMatch

open PoissonAtom

noncomputable def q (i : ℕ) : ℝ :=
  if i = 0 then 1 / 97 else if i = 97 then 96 / 97 else 0

theorem outside (i : ℕ) (hi : i ∉ ({0, 97} : Finset ℕ)) : q i = 0 := by
  have h0 : i ≠ 0 := fun h => hi (by simp [h])
  have h97 : i ≠ 97 := fun h => hi (by simp [h])
  simp [q, h0, h97]

theorem weighted (f : ℕ → ℝ) :
    HasSum (fun i => q i * f i) (1 / 97 * f 0 + 96 / 97 * f 97) := by
  have h : HasSum (fun i => q i * f i) (∑ i ∈ ({0, 97} : Finset ℕ), q i * f i) :=
    hasSum_sum_of_ne_finset_zero fun i hi => by rw [outside i hi, zero_mul]
  rw [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({97} : Finset ℕ)),
    Finset.sum_singleton] at h
  exact h

theorem second_factorial :
    (∑' i : ℕ, q i * ((i : ℝ) * ((i : ℝ) - 1))) = 96 ^ 2 := by
  rw [(weighted (fun i => (i : ℝ) * ((i : ℝ) - 1))).tsum_eq]
  norm_num

theorem third : coeff 96 3 q = -4 := by
  have hden : Real.sqrt (((3 : ℕ).factorial : ℝ) * 96 ^ 3) = 2304 := by
    rw [show ((3 : ℕ).factorial : ℝ) * 96 ^ 3 = 2304 ^ 2 by norm_num [Nat.factorial],
      Real.sqrt_sq (by norm_num)]
  have expand (f : ℕ → ℝ) :
      (∑ j ∈ Finset.range (3 + 1), f j) = f 0 + f 1 + f 2 + f 3 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
  rw [coeff, (weighted (C 96 3)).tsum_eq]
  simp only [C, hden, expand]
  norm_num [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
    show (3 : ℕ).choose 2 = 3 from rfl, Nat.descFactorial_zero, Nat.descFactorial_one,
    show (0 : ℕ).descFactorial 2 = 0 from rfl, show (0 : ℕ).descFactorial 3 = 0 from rfl,
    show (97 : ℕ).descFactorial 2 = 9312 from rfl,
    show (97 : ℕ).descFactorial 3 = 884640 from rfl]

/-- The mean and second factorial moment agree with those of Poisson(96). -/
theorem matched :
    (0 : ℝ) < 96 ∧ (∀ i, 0 ≤ q i) ∧ HasSum q 1 ∧ (Function.support q).Finite ∧
    (∑' i : ℕ, q i * (i : ℝ)) = 96 ∧
    (∑' i : ℕ, q i * (i.descFactorial 2 : ℝ)) = 96 ^ 2 ∧
    coeff 96 3 q = -4 ∧ D 96 q < coeff 96 3 q ^ 2 / 2 := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, third, ?_⟩
  · intro i
    unfold q
    split_ifs <;> norm_num
  · have h := weighted (fun _ => 1)
    norm_num at h
    exact h
  · apply (Finset.finite_toSet ({0, 97} : Finset ℕ)).subset
    intro i hi
    by_contra h
    exact hi (outside i h)
  · rw [(weighted (fun i => (i : ℝ))).tsum_eq]
    norm_num
  · rw [(weighted (fun i => (i.descFactorial 2 : ℝ))).tsum_eq]
    norm_num [show (97 : ℕ).descFactorial 2 = 9312 from rfl,
      show (0 : ℕ).descFactorial 2 = 0 from rfl]
  · rw [third, D, (weighted (fun i => Real.log (q i / pois 96 i))).tsum_eq,
      show q 0 = 1 / 97 from rfl, show q 97 = 96 / 97 from rfl]
    exact lt_trans (add_lt_add
      (mul_lt_mul_of_pos_left PoissonLarge.log_zero (by norm_num : (0 : ℝ) < 1 / 97))
      (mul_lt_mul_of_pos_left PoissonLarge.log_bound (by norm_num : (0 : ℝ) < 96 / 97)))
      (by norm_num)

end PoissonMatch
