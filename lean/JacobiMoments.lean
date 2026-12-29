import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Moments for the Jacobi measure with exponents zero and denominator x² + b. -/

noncomputable section
open MeasureTheory Set

namespace JacobiCritical

/-- The j-th moment for the reciprocal quadratic weight on the full interval. -/
def moment (b : ℝ) (j : ℕ) : ℝ := ∫ x in (-1 : ℝ)..1, x ^ j / (x^2 + b)

theorem integrable_monomial {b : ℝ} (hb : 0 < b) (j : ℕ) (s t : ℝ) :
    IntervalIntegrable (fun x : ℝ => x^j / (x^2 + b)) volume s t := by
  apply Continuous.intervalIntegrable
  exact (continuous_id.pow j).div (by fun_prop) fun x => by
    change x^2 + b ≠ 0
    positivity

theorem moment_odd {b : ℝ} {j : ℕ} (hj : Odd j) : moment b j = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
    (fun x : ℝ => x^j / (x^2 + b))
  simp only [hj.neg_pow, neg_sq, neg_div, intervalIntegral.integral_neg, neg_neg] at h
  unfold moment
  linarith

theorem moment_step {b : ℝ} (hb : 0 < b) (j : ℕ) :
    moment b (j+2) + b * moment b j =
      ((1:ℝ) ^ (j+1) - (-1:ℝ) ^ (j+1)) / (j+1 : ℝ) := by
  unfold moment
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
    (integrable_monomial hb _ _ _) ((integrable_monomial hb j _ _).const_mul b)]
  rw [← integral_pow]
  apply intervalIntegral.integral_congr
  intro x _
  have hd : 0 < x^2 + b := by positivity
  simp only [pow_add, ← mul_div_assoc, ← add_div]
  field_simp

theorem second_bounds {b : ℝ} (hb : 0 < b) (hu : b ≤ 1/10000) :
    91/50 ≤ moment b 2 ∧ moment b 2 ≤ 2 := by
  let f : ℝ → ℝ := fun x => x^2 / (x^2 + b)
  have fi : ∀ s t, IntervalIntegrable f volume s t := integrable_monomial hb 2
  have lb : ∀ x : ℝ, 1/400 ≤ x^2 → 25/26 ≤ f x := by
    intro x hx
    exact (le_div_iff₀ (by positivity : (0:ℝ) < x^2+b)).2 (by linarith)
  have cl : (∫ _ : ℝ in (-1 : ℝ)..(-1/20), (25:ℝ)/26) ≤
      ∫ x in (-1 : ℝ)..(-1/20), f x := by
    apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const (fi _ _)
    intro x hx
    exact lb x (by nlinarith [hx.2])
  have cr : (∫ _ : ℝ in (1/20 : ℝ)..1, (25:ℝ)/26) ≤
      ∫ x in (1/20 : ℝ)..1, f x := by
    apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const (fi _ _)
    intro x hx
    exact lb x (by nlinarith [hx.1])
  have cm : 0 ≤ ∫ x in (-1/20 : ℝ)..(1/20), f x := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro x _
    unfold f
    positivity
  have top : (∫ x in (-1:ℝ)..1, f x) ≤ ∫ _ : ℝ in (-1:ℝ)..1, (1:ℝ) := by
    apply intervalIntegral.integral_mono_on (by norm_num) (fi _ _) intervalIntegrable_const
    intro x _
    exact (div_le_one (by positivity : (0:ℝ) < x^2+b)).2 (by linarith)
  norm_num [intervalIntegral.integral_const] at cl cr top
  change 91/50 ≤ (∫ x in (-1:ℝ)..1, f x) ∧ (∫ x in (-1:ℝ)..1, f x) ≤ 2
  refine ⟨?_, top⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (fi (-1) (-1/20)) (fi _ 1),
      ← intervalIntegral.integral_add_adjacent_intervals (fi (-1/20) (1/20)) (fi _ 1)]
  linarith

#print axioms moment
#print axioms integrable_monomial
#print axioms moment_odd
#print axioms moment_step
#print axioms second_bounds

end JacobiCritical
