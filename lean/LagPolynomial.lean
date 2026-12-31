import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Field
import Mathlib.Tactic.Linarith

namespace LagCounter

noncomputable def lagTwo (s x : ℝ) : ℝ :=
  (x ^ 2 - 2 * (s + 1) * x + s * (s + 1)) /
    Real.sqrt (2 * s * (s + 1))

theorem lagTwo_le {x : ℝ}
    (hx : x ∈ Set.Icc (1 / 2 : ℝ) (3 / 2 : ℝ)) :
    lagTwo (1 / 100) x ≤ -4 := by
  rcases hx with ⟨hlo, hhi⟩
  have hprod : (x - 1 / 2) * (x - 3 / 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlo) (sub_nonpos.mpr hhi)
  have hnum :
      x ^ 2 - 2 * ((1 / 100 : ℝ) + 1) * x +
          (1 / 100 : ℝ) * ((1 / 100 : ℝ) + 1) ≤ -(7 / 10 : ℝ) := by
    nlinarith [hprod]
  have hden_pos :
      0 < Real.sqrt (2 * (1 / 100 : ℝ) * ((1 / 100 : ℝ) + 1)) :=
    Real.sqrt_pos.mpr (by norm_num)
  have hden_lt :
      Real.sqrt (2 * (1 / 100 : ℝ) * ((1 / 100 : ℝ) + 1)) < 4 / 25 := by
    apply (Real.sqrt_lt (by norm_num) (by norm_num)).mpr
    norm_num
  unfold lagTwo
  apply (div_le_iff₀ hden_pos).mpr
  linarith

theorem lagTwo_continuous (s : ℝ) : Continuous (lagTwo s) := by
  have hnum : Continuous (fun x : ℝ => x ^ 2 - 2 * (s + 1) * x + s * (s + 1)) :=
    ((continuous_id.pow 2).sub (continuous_const.mul continuous_id)).add continuous_const
  exact hnum.div_const (Real.sqrt (2 * s * (s + 1)))

end LagCounter
