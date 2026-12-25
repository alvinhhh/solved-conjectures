import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The choice of the radius `τ` and the explicit polynomial bound. -/
namespace ColourFormal

/-- `P(1/ε) = 16000 (1 + 1/(3ε))^a` with `a = log 4 / log (3/2)`. -/
noncomputable def polyBound (ε : ℝ) : ℝ :=
  16000 * (1 + 1 / (3 * ε)) ^ (Real.log 4 / Real.log (3 / 2))

theorem log_three_halves_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)

/-- The radius: `ρ = τ - 1 = ⌈log_{3/2}(1 + 1/(3ε))⌉`. -/
theorem exists_radius {ε : ℝ} (hε : 0 < ε) : ∃ ρ : ℕ, 1 ≤ ρ ∧
    1 + 1 / (3 * ε) ≤ (3 / 2 : ℝ) ^ ρ ∧ ((1000 * 4 ^ (ρ + 1) : ℕ) : ℝ) ≤ polyBound ε := by
  have hy : 1 < 1 + 1 / (3 * ε) := by
    have : 0 < 1 / (3 * ε) := by positivity
    linarith
  unfold polyBound
  generalize 1 + 1 / (3 * ε) = y at hy
  have hy0 : 0 < y := by linarith
  have hx : 0 < Real.log y / Real.log (3 / 2) := div_pos (Real.log_pos hy) log_three_halves_pos
  refine ⟨⌈Real.log y / Real.log (3 / 2)⌉₊, Nat.ceil_pos.mpr hx, ?_, ?_⟩
  · have h1 : y = (3 / 2 : ℝ) ^ (Real.log y / Real.log (3 / 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ log_three_halves_pos.ne', Real.exp_log hy0]
    calc y = _ := h1
      _ ≤ (3 / 2 : ℝ) ^ ((⌈Real.log y / Real.log (3 / 2)⌉₊ : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = _ := Real.rpow_natCast _ _
  · have h2 : (4 : ℝ) ^ (Real.log y / Real.log (3 / 2)) =
        y ^ (Real.log 4 / Real.log (3 / 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hy0]
      congr 1; ring
    have h3 : (4 : ℝ) ^ ⌈Real.log y / Real.log (3 / 2)⌉₊ ≤
        4 ^ (Real.log y / Real.log (3 / 2)) * 4 := by
      calc (4 : ℝ) ^ ⌈Real.log y / Real.log (3 / 2)⌉₊
          = (4 : ℝ) ^ ((⌈Real.log y / Real.log (3 / 2)⌉₊ : ℕ) : ℝ) :=
            (Real.rpow_natCast _ _).symm
        _ ≤ (4 : ℝ) ^ (Real.log y / Real.log (3 / 2) + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.ceil_lt_add_one hx.le).le
        _ = _ := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
    rw [← h2]
    push_cast
    rw [pow_succ]
    linarith

/-- The exponent `log 4 / log (3/2)` is below `3.42`. -/
theorem exponent_lt : Real.log 4 / Real.log (3 / 2) < 171 / 50 := by
  rw [div_lt_iff₀ log_three_halves_pos]
  have h1 : Real.log ((4 : ℝ) ^ 50) < Real.log ((3 / 2 : ℝ) ^ 171) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h1
  push_cast at h1
  linarith

/-- A genuine polynomial bound of degree 4 in `1/ε`. -/
theorem polyBound_le {ε : ℝ} (hε : 0 < ε) : polyBound ε ≤ 16000 * (1 + 1 / (3 * ε)) ^ 4 := by
  unfold polyBound
  have h1 : 1 ≤ 1 + 1 / (3 * ε) := by
    have : 0 < 1 / (3 * ε) := by positivity
    linarith
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by have := exponent_lt; push_cast; linarith)

end ColourFormal

#print axioms ColourFormal.polyBound
#print axioms ColourFormal.log_three_halves_pos
#print axioms ColourFormal.exists_radius
#print axioms ColourFormal.exponent_lt
#print axioms ColourFormal.polyBound_le
