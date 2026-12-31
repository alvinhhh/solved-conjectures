import RecordKernel
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! Strict harmonic comparisons, with the Euler constant in both bounds. -/
noncomputable section
open Real
namespace ForestPeak

theorem harm_eq (k : ℕ) : harm k + 1 = (harmonic (k+1) : ℝ) := by
  induction k with
  | zero => simp [harm]
  | succ k ih =>
    rw [show harm (k+1) = harm k + d k from Finset.sum_range_succ _ _,
      harmonic_succ (k+1), Rat.cast_add, ← ih, d]
    push_cast
    rw [show (k : ℝ)+1+1 = (k : ℝ)+2 by ring, one_div]
    ring

theorem harm_log_lower (k : ℕ) : log ((k : ℝ)+1) + eulerMascheroniConstant - 1 < harm k := by
  have e := eulerMascheroniConstant_lt_eulerMascheroniSeq' (k+1)
  rw [eulerMascheroniSeq', ite_eq_right (Nat.succ_ne_zero k), ← harm_eq, Nat.cast_succ] at e
  linarith

theorem harm_log_upper (k : ℕ) : harm k < log ((k : ℝ)+2) + eulerMascheroniConstant - 1 := by
  have e := eulerMascheroniSeq_lt_eulerMascheroniConstant (k+1)
  rw [eulerMascheroniSeq, ← harm_eq, Nat.cast_succ, show (k : ℝ)+1+1 = (k : ℝ)+2 by ring] at e
  linarith

theorem log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y*(log x - log y) ≤ x-y := by
  have e := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne', le_sub_iff_add_le, le_div_iff₀ hy] at e
  linarith

end ForestPeak
