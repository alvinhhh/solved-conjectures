import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedVariables true
set_option linter.unusedTactic true

namespace DisjointMixture

private theorem homogeneous_nonneg (A B E : ℝ)
    (h : ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      0 ≤ A * a ^ 2 + E * a * (1 - a) + B * (1 - a) ^ 2)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x + y) :
    0 ≤ A * x ^ 2 + E * x * y + B * y ^ 2 := by
  let a : ℝ := x / (x + y)
  have ha0 : 0 ≤ a := div_nonneg hx hxy.le
  have ha1 : a ≤ 1 := (div_le_one hxy).2 (by linarith only [hy])
  have hax : a * (x + y) = x := div_mul_cancel₀ x hxy.ne'
  have hby : (1 - a) * (x + y) = y := by
    nlinarith only [hax]
  calc
    0 ≤ (A * a ^ 2 + E * a * (1 - a) + B * (1 - a) ^ 2) * (x + y) ^ 2 :=
      mul_nonneg (h a ha0 ha1) (sq_nonneg (x + y))
    _ = A * (a * (x + y)) ^ 2 +
        E * (a * (x + y)) * ((1 - a) * (x + y)) +
        B * ((1 - a) * (x + y)) ^ 2 := by ring
    _ = A * x ^ 2 + E * x * y + B * y ^ 2 := by rw [hax, hby]

theorem two_by_two (A B E : ℝ) :
    (∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      0 ≤ A*a^2 + E*a*(1-a) + B*(1-a)^2) ↔
      0 ≤ A ∧ 0 ≤ B ∧ -2 * Real.sqrt (A*B) ≤ E := by
  constructor
  · intro h
    have hA : 0 ≤ A := by
      simpa using h 1 (by norm_num) (by norm_num)
    have hB : 0 ≤ B := by
      simpa using h 0 (by norm_num) (by norm_num)
    refine ⟨hA, hB, ?_⟩
    by_cases hE : 0 ≤ E
    · linarith only [hE, Real.sqrt_nonneg (A * B)]
    · have hEneg : E < 0 := lt_of_not_ge hE
      have hD : 0 < A + B - E := by
        linarith only [hA, hB, hEneg]
      have hquad :
          0 ≤ A * (2 * B - E) ^ 2 + E * (2 * B - E) * (2 * A - E) +
            B * (2 * A - E) ^ 2 :=
        homogeneous_nonneg A B E h (2 * B - E) (2 * A - E)
          (by linarith only [hB, hEneg])
          (by linarith only [hA, hEneg])
          (by linarith only [hD])
      have hfactor : 0 ≤ (A + B - E) * (4 * (A * B) - E ^ 2) := by
        nlinarith only [hquad]
      have hdisc : 0 ≤ 4 * (A * B) - E ^ 2 :=
        nonneg_of_mul_nonneg_right hfactor hD
      have hbound : -E / 2 ≤ Real.sqrt (A * B) :=
        Real.le_sqrt_of_sq_le (by nlinarith only [hdisc])
      linarith only [hbound]
  · rintro ⟨hA, hB, hE⟩ a ha0 ha1
    have hcross : 0 ≤ (E + 2 * Real.sqrt (A * B)) * a * (1 - a) :=
      mul_nonneg (mul_nonneg (by linarith only [hE]) ha0)
        (by linarith only [ha1])
    have hidentity :
        A * a ^ 2 + E * a * (1 - a) + B * (1 - a) ^ 2 =
          (Real.sqrt A * a - Real.sqrt B * (1 - a)) ^ 2 +
            (E + 2 * Real.sqrt (A * B)) * a * (1 - a) := by
      calc
        A * a ^ 2 + E * a * (1 - a) + B * (1 - a) ^ 2 =
            (Real.sqrt A) ^ 2 * a ^ 2 + E * a * (1 - a) +
              (Real.sqrt B) ^ 2 * (1 - a) ^ 2 := by
          rw [Real.sq_sqrt hA, Real.sq_sqrt hB]
        _ = (Real.sqrt A * a - Real.sqrt B * (1 - a)) ^ 2 +
            (E + 2 * Real.sqrt (A * B)) * a * (1 - a) := by
          rw [Real.sqrt_mul hA B]
          ring
    rw [hidentity]
    exact add_nonneg (sq_nonneg _) hcross

#print axioms two_by_two

end DisjointMixture
