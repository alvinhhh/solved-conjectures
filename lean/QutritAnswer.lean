import QutritInputs
import QutritMidpoint
import QutritPerturbed

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Qutrit
open scoped ComplexOrder
open Matrix

/-- Density matrices here have strictly positive spectrum. -/
def FullState (A : State) : Prop :=
  A.IsHermitian ∧ A.PosDef ∧ A.trace = 1

def tStar : ℝ := 4398050705409 / 8796093022210

theorem outputs_half :
    mix (1/2) left right = mat 0 1 ∧ mix (1/2) right left = mat 0 (-1) := by
  have h : Real.sqrt ((1/2 : ℝ) * (1 - 1/2)) = 1/2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  rw [mix_left, mix_right, h]
  norm_num

theorem outputs_shift :
    mix tStar left right = mat (4194304 / 4398046511105) (4398046511103 / 4398046511105) ∧
    mix tStar right left = mat (-4194304 / 4398046511105) (-4398046511103 / 4398046511105) := by
  have h : Real.sqrt (tStar * (1 - tStar)) = 4398046511103 / 8796093022210 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num [tStar]) (by norm_num)).2 (by norm_num [tStar])
  rw [mix_left, mix_right, h]
  norm_num [tStar]

theorem gain_improves : gain left right (1/2) + 334 / 10^15 < gain left right tStar := by
  unfold gain
  rw [outputs_half.1, outputs_half.2, outputs_shift.1, outputs_shift.2]
  have h := add_le_add midpoint_left.2 midpoint_right.2
  have k := add_le_add perturbed_left.2 perturbed_right.2
  linarith only [h, k]

/-- For the same two input states the gain is strictly larger at an interior
parameter than at the midpoint. Both output pairs are full-rank states. -/
theorem counterexample :
    FullState left ∧ FullState right ∧ 1/2 < tStar ∧ tStar < 1 ∧
    FullState (mix (1/2) left right) ∧ FullState (mix (1/2) right left) ∧
    FullState (mix tStar left right) ∧ FullState (mix tStar right left) ∧
    gain left right (1/2) < gain left right tStar := by
  have valid (u v : ℝ) (hp : (mat u v).PosDef) : FullState (mat u v) :=
    ⟨mat_hermitian _ _, hp, mat_trace _ _⟩
  have strict : gain left right (1/2) < gain left right tStar :=
    lt_trans (lt_add_of_pos_right _ (by norm_num)) gain_improves
  rw [outputs_half.1, outputs_half.2, outputs_shift.1, outputs_shift.2]
  exact ⟨valid _ _ left_positive, valid _ _ right_positive, by norm_num [tStar],
    by norm_num [tStar], valid _ _ midpoint_left.1, valid _ _ midpoint_right.1,
    valid _ _ perturbed_left.1, valid _ _ perturbed_right.1, strict⟩

end Qutrit
