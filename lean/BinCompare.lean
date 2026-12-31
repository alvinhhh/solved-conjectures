import BinShape
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BinCompare

open BinShape

theorem compareExp {y d E K : ℝ} (hy : 0 ≤ y) (hd : 0 ≤ d) (hE : 0 ≤ E)
    (hupper : E ≤ y^2) (hK : E/2 < K-d) :
    poly (y+d) < Real.exp K * (poly y - E) := by
  have hA : 2 ≤ poly y - E := by
    unfold poly
    linarith only [hy, hupper]
  have hP : 2 ≤ poly y := by linarith only [hA, hE]
  have hgap : poly y < Real.exp (K - d) * (poly y - E) := by
    calc
      poly y ≤ (E / 2 + 1) * (poly y - E) := by
        linarith only [mul_le_mul_of_nonneg_left hA hE]
      _ < Real.exp (K - d) * (poly y - E) := by
        refine mul_lt_mul_of_pos_right ?_ (by linarith only [hA])
        linarith only [hK, Real.add_one_le_exp (K - d)]
  calc
    poly (y + d) ≤ (1 + d + d ^ 2 / 2) * poly y := by
      have hquad := mul_le_mul_of_nonneg_left hP (sq_nonneg d)
      unfold poly at hquad ⊢
      linarith only [hquad, mul_nonneg hd (sq_nonneg y)]
    _ ≤ Real.exp d * poly y :=
      mul_le_mul_of_nonneg_right (Real.quadratic_le_exp_of_nonneg hd) (by linarith only [hP])
    _ < Real.exp d * (Real.exp (K - d) * (poly y - E)) :=
      mul_lt_mul_of_pos_left hgap (Real.exp_pos d)
    _ = Real.exp K * (poly y - E) := by
      rw [← mul_assoc, ← Real.exp_add, show d + (K - d) = K by ring]

end BinCompare
