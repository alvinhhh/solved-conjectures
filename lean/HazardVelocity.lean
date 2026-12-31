import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace HazardVelocity

/-- Choose constant speed and duration for prescribed length and power cost. -/
theorem exact_transport {r L E : ℝ} (_hr : 0 < r) (hr1 : r ≠ 1)
    (hL : 0 < L) (hE : 0 < E) :
    ∃ v > (0 : ℝ), ∃ t > (0 : ℝ), t * v = L ∧ t * v ^ r = E := by
  let v := (E / L) ^ (1 / (r - 1))
  have hratio := div_pos hE hL
  have hv : 0 < v := Real.rpow_pos_of_pos hratio _
  have hp : v ^ (r - 1) = E / L := by
    unfold v
    rw [one_div, Real.rpow_inv_rpow hratio.le (sub_ne_zero.mpr hr1)]
  refine ⟨v, hv, L / v, div_pos hL hv, div_mul_cancel₀ L hv.ne', ?_⟩
  rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_sub_one hv.ne' r, hp,
    mul_div_cancel₀ E hL.ne']

/-- The output for any mass is the power cost times the mass per unit length. -/
theorem weighted_output {r v t L E : ℝ} (hv : 0 < v) (ht : 0 < t)
    (hL : t * v = L) (hE : t * v ^ r = E) (mass : ℝ) :
    v ^ (r - 1) * mass = E * (mass / L) := by
  have hp : E / L = v ^ (r - 1) := by
    rw [← hE, ← hL, mul_div_mul_left _ _ ht.ne', Real.rpow_sub_one hv.ne' r]
  rw [← hp, div_mul_eq_mul_div, mul_div_assoc]

/-- One traversal makes both fixed multiples of its power cost arbitrarily small. -/
theorem cheap_transport {r L ε : ℝ} (hr : 0 < r) (hr1 : r ≠ 1)
    (hL : 0 < L) (hε : 0 < ε) (a b : ℝ) :
    ∃ v > (0 : ℝ), ∃ t > (0 : ℝ), t * v = L ∧
      t * v ^ r * a < ε ∧ t * v ^ r * b < ε := by
  let M := max 0 (max a b)
  have hM : 0 ≤ M := le_max_left _ _
  have hstep : M < M + 1 := lt_add_one M
  have hpos := hM.trans_lt hstep
  have hE := div_pos hε hpos
  obtain ⟨v, hv, t, ht, hlen, hcost⟩ := exact_transport hr hr1 hL hE
  refine ⟨v, hv, t, ht, hlen, ?_⟩
  rw [hcost]
  have small (x : ℝ) (hx : x ≤ max a b) : ε / (M + 1) * x < ε := by
    have hxM : x ≤ M := hx.trans (le_max_right _ _)
    exact (mul_lt_mul_of_pos_left (hxM.trans_lt hstep) hE).trans_eq
      (div_mul_cancel₀ ε hpos.ne')
  exact ⟨small a (le_max_left _ _), small b (le_max_right _ _)⟩

end HazardVelocity
