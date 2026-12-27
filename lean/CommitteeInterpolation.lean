import CommitteeReal
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace CommitteeReal
open Finset Set

/-- Inclusion-exclusion polynomial with positive real load (Burns, equation 60). -/
def interpolation (m k : ℕ) (r : ℝ) : ℝ :=
  ∑ i ∈ range (k+1), (-1 : ℝ)^i * (k.choose i : ℝ) *
    (((m-i).choose k : ℝ) / (m.choose k : ℝ))^r

theorem sixty_four {r : ℝ} (hr : 0 < r) : interpolation 64 62 r = value r := by
  have h₀ : Nat.choose 64 62 = 2016 := by
    rw [Nat.choose_symm_of_eq_add (b := 2) (by decide), Nat.choose_two_right]
  have h₁ : Nat.choose 63 62 = 63 := by
    rw [Nat.choose_symm_of_eq_add (b := 1) (by decide), Nat.choose_one_right]
  have h₂ : Nat.choose 62 2 = 1891 := by rw [Nat.choose_two_right]
  unfold interpolation
  rw [← sum_subset (s₁ := range 3) (s₂ := range (62+1))
    (range_mono (by decide)) (by
      intro i _ hi
      have h : 64 - i < 62 := by
        simp only [Finset.mem_range] at hi
        omega
      rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_div, Real.zero_rpow hr.ne', mul_zero])]
  norm_num [sum_range_succ, h₀, h₁, h₂, Nat.choose_one_right, Nat.choose_self,
    Nat.choose_zero_right, Real.one_rpow, value]
  ring

theorem unrestricted_failure (M : ℝ) :
    ∃ r ∈ Icc (1 : ℝ) (65 / 64), 0 < interpolation 64 62 r ∧
      interpolation 64 62 r < 1 ∧ M < -r * Real.log (interpolation 64 62 r) / 64 := by
  obtain ⟨r, hr, h⟩ := unbounded_efficiency M
  refine ⟨r, hr, ?_⟩
  rw [sixty_four (lt_of_lt_of_le zero_lt_one hr.1)]
  exact h

#print axioms interpolation
#print axioms sixty_four
#print axioms unrestricted_failure
end CommitteeReal
