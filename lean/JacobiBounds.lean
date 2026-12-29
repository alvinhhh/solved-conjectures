import JacobiMoments

/-! A coefficient bound and the three disjoint intervals for the critical squares. -/

noncomputable section
open Set

namespace JacobiCritical

/-- Integral of x times the monic Legendre polynomial of degree five. -/
def J5 (b : ℝ) : ℝ := moment b 6 - 10/9 * moment b 4 + 5/21 * moment b 2

/-- Integral of x times the monic Legendre polynomial of degree seven. -/
def J7 (b : ℝ) : ℝ :=
  moment b 8 - 21/13 * moment b 6 + 105/143 * moment b 4 - 35/429 * moment b 2

def mix (b : ℝ) : ℝ := -J7 b / J5 b

theorem bounds {b : ℝ} (hb : 0 < b) (hu : b ≤ 1/10000) :
    0 < J5 b ∧ 1/5 < mix b ∧ mix b < 3/10 := by
  obtain ⟨hl, hr⟩ := second_bounds hb hu
  have h4 := moment_step hb 2
  have h6 := moment_step hb 4
  have h8 := moment_step hb 6
  norm_num at h4 h6 h8
  have h2p : 0 ≤ moment b 2 := by linarith
  have h2l := mul_nonneg hb.le h2p
  have h2u := mul_le_mul hu hr h2p (by norm_num)
  have h4p : 0 ≤ moment b 4 := by linarith
  have h4l := mul_nonneg hb.le h4p
  have h4u := mul_le_mul hu (show moment b 4 ≤ 1 by linarith) h4p (by norm_num)
  have h6p : 0 ≤ moment b 6 := by linarith
  have h6l := mul_nonneg hb.le h6p
  have h6u := mul_le_mul hu (show moment b 6 ≤ 1 by linarith) h6p (by norm_num)
  have h5 : 0 < J5 b := by unfold J5; linarith
  refine ⟨h5, (lt_div_iff₀ h5).2 ?_, (div_lt_iff₀ h5).2 ?_⟩
  · unfold J7 J5
    linarith
  · unfold J7 J5
    linarith

theorem constraint {b : ℝ} (hb : 0 < b) (hu : b ≤ 1/10000) :
    J7 b + mix b * J5 b = 0 := by
  rw [mix, div_mul_cancel₀ _ (bounds hb hu).1.ne', add_neg_cancel]

/-- Q' as a cubic in the square of the argument. -/
def cubic (c t : ℝ) : ℝ :=
  7*t^3 + (-105/13 + 28/3*c)*t^2 + (315/143 - 56/9*c)*t - 35/429 + 4/9*c

theorem three_squares {c : ℝ} (hl : 1/5 < c) (hr : c < 3/10) :
    ∃ u v w : ℝ, u ∈ Ioo (-1 : ℝ) 0 ∧ v ∈ Ioo (0:ℝ) (1/2) ∧
      w ∈ Ioo (1/2 : ℝ) 1 ∧ cubic c u = 0 ∧ cubic c v = 0 ∧ cubic c w = 0 := by
  have hc : Continuous (cubic c) := by unfold cubic; fun_prop
  have h₁ : cubic c (-1) < 0 := by unfold cubic; linarith
  have h₂ : 0 < cubic c 0 := by unfold cubic; linarith
  have h₃ : cubic c (1/2) < 0 := by unfold cubic; linarith
  have h₄ : 0 < cubic c 1 := by unfold cubic; linarith
  obtain ⟨u, hu, eu⟩ := intermediate_value_Ioo (by norm_num : (-1:ℝ) ≤ 0)
    hc.continuousOn (show (0 : ℝ) ∈ Ioo (cubic c (-1)) (cubic c 0) from ⟨h₁, h₂⟩)
  obtain ⟨v, hv, ev⟩ := intermediate_value_Ioo' (by norm_num : (0:ℝ) ≤ 1/2)
    hc.continuousOn (show (0 : ℝ) ∈ Ioo (cubic c (1/2)) (cubic c 0) from ⟨h₃, h₂⟩)
  obtain ⟨w, hw, ew⟩ := intermediate_value_Ioo (by norm_num : (1/2:ℝ) ≤ 1)
    hc.continuousOn (show (0 : ℝ) ∈ Ioo (cubic c (1/2)) (cubic c 1) from ⟨h₃, h₄⟩)
  exact ⟨u, v, w, hu, hv, hw, eu, ev, ew⟩

#print axioms J5
#print axioms J7
#print axioms mix
#print axioms bounds
#print axioms constraint
#print axioms cubic
#print axioms three_squares

end JacobiCritical
