import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option warningAsError true

namespace RadialDesign

noncomputable def amp (r s : ℝ) : ℝ := (r / s + s / r) / 2

noncomputable def tau (r : ℝ) : ℝ := (r + r⁻¹) / 2

private theorem tau_pos (r : ℝ) (hr : 0 < r) : 0 < tau r := by
  unfold tau
  positivity

private theorem ratio_bounds (r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (h : s ≤ r) : s / r ≤ tau r / tau s ∧ tau r / tau s ≤ r / s := by
  have ht : 0 < tau s := tau_pos s hs
  have hsq : s * s ≤ r * r := mul_self_le_mul_self (le_of_lt hs) h
  constructor
  · apply (div_le_div_iff₀ hr ht).2
    unfold tau
    field_simp
    nlinarith
  · apply (div_le_div_iff₀ ht hs).2
    unfold tau
    field_simp
    nlinarith

private theorem amp_le_of_bounds (R S X Y : ℝ)
    (hR : 0 < R) (hS : 0 < S) (hX : 0 < X) (hY : 0 < Y)
    (hlo : S / R ≤ X / Y) (hhi : X / Y ≤ R / S) :
    amp X Y ≤ amp R S := by
  have hlo' := (div_le_div_iff₀ hR hY).1 hlo
  have hhi' := (div_le_div_iff₀ hY hS).1 hhi
  have hp := mul_nonneg (sub_nonneg.mpr hhi') (sub_nonneg.mpr hlo')
  unfold amp
  apply (mul_le_mul_iff_of_pos_right (show 0 < 2 * X * Y * R * S by positivity)).mp
  field_simp
  nlinarith

private theorem contract_ordered (r s : ℝ) (p : ℕ)
    (hr : 0 < r) (hs : 0 < s) (h : s ≤ r) :
    amp ((tau r)^p) ((tau s)^p) ≤ amp (r^p) (s^p) := by
  obtain ⟨hlo, hhi⟩ := ratio_bounds r s hr hs h
  have hlo' := pow_le_pow_left₀ (le_of_lt (div_pos hs hr)) hlo p
  have hhi' := pow_le_pow_left₀ (le_of_lt (div_pos (tau_pos r hr) (tau_pos s hs))) hhi p
  rw [div_pow, div_pow] at hlo' hhi'
  exact amp_le_of_bounds (r^p) (s^p) ((tau r)^p) ((tau s)^p)
    (pow_pos hr p) (pow_pos hs p) (pow_pos (tau_pos r hr) p)
    (pow_pos (tau_pos s hs) p) hlo' hhi'

theorem contract (r s : ℝ) (p : ℕ) (hr : 0 < r) (hs : 0 < s) :
    amp ((tau r)^p) ((tau s)^p) ≤ amp (r^p) (s^p) := by
  rcases le_total s r with h | h
  · exact contract_ordered r s p hr hs h
  · have hc := contract_ordered s r p hs hr h
    simpa only [amp, add_comm] using hc

end RadialDesign

#print axioms RadialDesign.amp
#print axioms RadialDesign.tau
#print axioms RadialDesign.contract
