import SingletonRows
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SingletonRatio
open Finset

open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Binary (M : Matrix ι ι ℝ) := ∀ i j, M i j = 0 ∨ M i j = 1
def supportRow (M : Matrix ι ι ℝ) (i : ι) := univ.filter fun j => M i j = 1

omit [DecidableEq ι] in
theorem row_apply {M : Matrix ι ι ℝ} (hm : Binary M) (x : ι → ℝ) (i : ι) :
    wt x (supportRow M i) = (M *ᵥ x) i := by
  unfold wt supportRow
  rw [sum_filter]
  change _ = ∑ j : ι, M i j * x j
  refine sum_congr rfl fun j _ => ?_
  rcases hm i j with h | h <;> simp [h]

/-- All components of an inverse image appear on one extreme ray. -/
theorem inverse_vector (M : Matrix ι ι ℝ) (hm : Binary M) (hu : IsUnit M.det)
    (u : ι → ℝ) (hv : ∀ i, u i = 0 ∨ u i = 1) :
    ∃ f : Finset (Option ι) → ℝ, Poly f ∧ Extreme f ∧ Reduced f none ∧
      f {none} = 1 ∧ ∀ j, f {some j} = |(M⁻¹ *ᵥ u) j| := by
  apply realize
  refine row_pins (supportRow M) _ ?_ ?_
  · intro i
    rw [row_apply hm, mulVec_mulVec, M.mul_nonsing_inv hu, one_mulVec]
    exact hv i
  · intro w hw j
    have he : M *ᵥ w = 0 := by
      ext i
      rw [← row_apply hm]
      exact hw i
    have hr := congrArg (fun y => M⁻¹ *ᵥ y) he
    rw [mulVec_mulVec, M.nonsing_inv_mul hu, one_mulVec, mulVec_zero] at hr
    exact congrFun hr j

theorem inverse_column (M : Matrix ι ι ℝ) (hm : Binary M) (hu : IsUnit M.det) (i : ι) :
    ∃ f : Finset (Option ι) → ℝ, Poly f ∧ Extreme f ∧ Reduced f none ∧
      f {none} = 1 ∧ ∀ j, f {some j} = |M⁻¹ j i| := by
  let u : ι → ℝ := Pi.single i 1
  have hu' (k : ι) : u k = 0 ∨ u k = 1 := by
    by_cases e : k = i <;> simp [u, e]
  have hs := inverse_vector M hm hu _ hu'
  unfold u at hs
  rw [mulVec_single_one] at hs
  exact hs

theorem inverse_entry {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hm : Binary M) (hu : IsUnit M.det) (i j : Fin n) :
    Fintype.card (Option (Fin n)) = n+1 ∧
    ∃ f : Finset (Option (Fin n)) → ℝ, Poly f ∧ Extreme f ∧ Reduced f none ∧
      f {none} = 1 ∧ f {some j} = |M⁻¹ j i| := by
  obtain ⟨f, hp, he, hr, ha, hs⟩ := inverse_column M hm hu i
  exact ⟨by simp, f, hp, he, hr, ha, hs j⟩

#print axioms Binary
#print axioms supportRow
#print axioms row_apply
#print axioms inverse_vector
#print axioms inverse_column
#print axioms inverse_entry
end SingletonRatio
