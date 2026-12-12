import ElephantInterface

open MeasureTheory
noncomputable section
namespace ElephantMoment

lemma amplitude_positive {ρ : ℝ} (hρ : 0 < ρ) (y : ℝ) : 0 < amplitude ρ y := by
  unfold amplitude
  positivity

lemma amplitude_power (ρ y : ℝ) (n : ℕ) :
    amplitude ρ y ^ (2*n) =
      Real.exp (-(↑(2*n) : ℝ)*y) / (ρ^(2*n) * 2^n) := by
  rw [amplitude, div_pow, mul_pow, ← Real.exp_nat_mul, mul_neg, neg_mul,
    pow_mul (Real.sqrt 2), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

namespace Inputs
variable {W Y : Measure ℝ} [IsProbabilityMeasure Y] {a ρ : ℝ} {D : ℝ → ℝ}
  (h : Inputs W Y a ρ D)
include h

lemma D_ne (n : ℕ) : D ↑(2*n) ≠ 0 := by
  have hp := integral_exp_pos (h.finite n)
  rw [h.laplace n] at hp
  intro he
  rw [he, mul_zero, div_zero] at hp
  exact lt_irrefl _ hp

lemma W_even_ne (n : ℕ) : (∫ w, w^(2*n) ∂W) ≠ 0 := by
  intro hw
  apply h.D_ne n
  rw [h.interp n, hw, mul_zero, zero_div]

omit [IsProbabilityMeasure Y] in
lemma amplitude_moment (n : ℕ) :
    (∫ y, amplitude ρ y ^ (2*n) ∂Y) =
    (Real.Gamma (1 + a * ↑(2*n)) / ((n.factorial : ℝ) * D ↑(2*n))) /
      (ρ^(2*n) * 2^n) := by
  simp only [amplitude_power, integral_div, h.laplace]
  rw [show 1 + (↑(2*n) : ℝ)/2 = (n : ℝ)+1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial]

lemma cancel_even (n : ℕ) :
    (∫ y, amplitude ρ y ^ (2*n) ∂Y) * (∫ w, w^(2*n) ∂W) = normalEven n := by
  have ha := h.a_pos
  have hr := h.rho_pos
  have hg : 0 < Real.Gamma (1 + a * ↑(2*n)) := Real.Gamma_pos_of_pos (by positivity)
  have hw := h.W_even_ne n
  have hf : 0 < ((2*n).factorial : ℝ) := by positivity
  rw [h.amplitude_moment, h.interp, normalEven]
  field_simp

end Inputs
end ElephantMoment
