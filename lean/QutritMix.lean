import Qutrit

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Qutrit
open Matrix

-- Keeping the commutator coefficient independent lets both orders use one expansion.
set_option maxHeartbeats 1000000 in
private theorem mix_aux (t s : ℝ) :
    (t : ℂ) • left + ((1 - t : ℝ) : ℂ) • right -
      (Complex.I * (s : ℂ)) • (left * right - right * left) =
    mat (2 * t - 1) (2 * s) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [left, right, mat] <;> ring_nf
  all_goals simp

theorem mix_left (t : ℝ) :
    mix t left right = mat (2 * t - 1) (2 * Real.sqrt (t * (1 - t))) :=
  mix_aux t (Real.sqrt (t * (1 - t)))

theorem mix_right (t : ℝ) :
    mix t right left = mat (-(2 * t - 1)) (-(2 * Real.sqrt (t * (1 - t)))) := by
  rw [mix, add_comm, ← neg_sub (left * right) (right * left), smul_neg]
  have h : 2 * (1 - t) - 1 = -(2 * t - 1) := by ring
  simpa only [sub_sub_cancel, h, Complex.ofReal_neg, mul_neg, neg_smul] using
    mix_aux (1 - t) (-Real.sqrt (t * (1 - t)))

theorem mat_hermitian (u v : ℝ) : (mat u v).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [mat]

theorem mat_trace (u v : ℝ) : (mat u v).trace = 1 := by
  rw [mat, Matrix.trace_fin_three_of]
  ring

end Qutrit
