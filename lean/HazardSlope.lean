import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

namespace HazardSlope

/-- A bounded deficit from the identity forces the separating slope to be one. -/
theorem slope_eq_one_and_identity {F G : ℝ → ℝ} {M c : ℝ}
    (hF : F 0 = 0)
    (h : ∀ z : ℝ, 0 < z → z - M ≤ G z ∧ G z ≤ c * z ∧ c * z ≤ F z ∧ F z ≤ z) :
    c = 1 ∧ ∀ z : ℝ, 0 ≤ z → F z = z := by
  have hc : c = 1 := by
    apply le_antisymm
    · obtain ⟨_, _, hlo, hhi⟩ := h 1 zero_lt_one
      simpa only [mul_one] using hlo.trans hhi
    · by_contra! hlt
      obtain ⟨z, hz⟩ := exists_gt (max 0 (M / (1 - c)))
      obtain ⟨hpos, hratio⟩ := max_lt_iff.mp hz
      have hscaled := (div_lt_iff₀' (sub_pos.mpr hlt)).mp hratio
      rw [sub_mul, one_mul] at hscaled
      obtain ⟨hlo, hhi, _, _⟩ := h z hpos
      linarith only [hscaled, hlo, hhi]
  refine ⟨hc, ?_⟩
  intro z hz
  rcases hz.eq_or_lt with heq | hpos
  · exact heq ▸ hF
  · obtain ⟨_, _, hlo, hhi⟩ := h z hpos
    rw [hc, one_mul] at hlo
    exact le_antisymm hhi hlo

/-- Remove a common positive exponent from an order comparison. -/
theorem le_of_rpow_le {x y r : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (_hy : 0 ≤ y)
    (h : y ^ r ≤ x ^ r) : y ≤ x := by
  exact le_of_not_gt fun hlt => (Real.rpow_lt_rpow hx hlt hr).not_ge h

end HazardSlope
