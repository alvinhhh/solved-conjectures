import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! The real inequalities behind types 3 and 4 of the static discharging. -/
namespace ColourFormal

/-- The arithmetic of type 3. -/
theorem type3 {u₁ u₂ u₃ o₁ o₂ o₃ τ : ℝ} (hτ : 0 ≤ τ) (h₁ : 0 ≤ u₁) (h₂ : 0 ≤ u₂) (h₃ : 0 ≤ u₃)
    (hz : u₁ = 0 ∨ u₂ = 0 ∨ u₃ = 0)
    (a12 : 2 / 3 * u₂ - τ ≤ o₁) (a13 : 2 / 3 * u₃ - τ ≤ o₁) (a21 : 2 / 3 * u₁ - τ ≤ o₂)
    (a23 : 2 / 3 * u₃ - τ ≤ o₂) (a31 : 2 / 3 * u₁ - τ ≤ o₃) (a32 : 2 / 3 * u₂ - τ ≤ o₃) :
    -(4 * τ) ≤ o₁ + o₂ + o₃ - (u₁ + u₂ + u₃) := by
  rcases hz with rfl | rfl | rfl
  · rcases le_total u₂ u₃ with h | h <;> linarith
  · rcases le_total u₁ u₃ with h | h <;> linarith
  · rcases le_total u₁ u₂ with h | h <;> linarith

/-- `f = 1 - a - b - c + (2/3)(2ab + ac + bc) ≥ 0` for `1 ≥ a ≥ b ≥ c ≥ 0`. -/
theorem type4_poly {a b c : ℝ} (h1 : a ≤ 1) (h2 : b ≤ a) (h3 : c ≤ b) (h4 : 0 ≤ c) :
    a + b + c ≤ 1 + 2 / 3 * (a * b) + 2 / 3 * (a * b) + 2 / 3 * (a * c) + 2 / 3 * (b * c) := by
  have hb : 0 ≤ b := h4.trans h3
  by_cases h5 : 1 ≤ 2 / 3 * (a + b)
  · have e1 := mul_nonneg h4 (sub_nonneg.mpr h5)
    have e2 := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (h2.trans h1))
    have e3 := mul_nonneg (hb.trans h2) hb
    linarith
  · have e1 := mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr (not_le.mp h5).le)
    have e2 : 0 ≤ (1 - a) * (1 - 2 * b) + 2 / 3 * (b * b) := by
      rcases le_total b (1 / 2) with h6 | h6
      · have := mul_nonneg (sub_nonneg.mpr h1) (by linarith : 0 ≤ 1 - 2 * b)
        have := mul_nonneg hb hb
        linarith
      · have := mul_nonneg (sub_nonneg.mpr h2) (by linarith : 0 ≤ 2 * b - 1)
        have := mul_self_nonneg (4 * b - 9 / 4)
        linarith
    linarith

theorem type4_three {a b c o₁ o₂ o₃ o₄ τ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha' : a ≤ 1) (hb' : b ≤ 1) (hc' : c ≤ 1)
    (a1 : 2 / 3 * (b * c) - τ ≤ o₁) (a2 : 2 / 3 * (a * c) - τ ≤ o₂)
    (a3 : 2 / 3 * (a * b) - τ ≤ o₃) (a4 : 2 / 3 * (a * b) - τ ≤ o₄)
    (a5 : 2 / 3 * (a * c) - τ ≤ o₄) (a6 : 2 / 3 * (b * c) - τ ≤ o₄) :
    -(4 * τ) ≤ 1 + (o₁ + o₂ + o₃ + o₄) - (a + b + c) := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3
  · have := type4_poly hc' h2 h1 ha; linarith [mul_comm a b, mul_comm b c, mul_comm a c]
  · have := type4_poly hc' h2 h1 ha; linarith [mul_comm a b, mul_comm b c, mul_comm a c]
  · have := type4_poly hb' h2 h3 ha; linarith [mul_comm a b, mul_comm b c, mul_comm a c]
  · have := type4_poly hb' h1 h3 hc; linarith [mul_comm a b, mul_comm b c, mul_comm a c]
  · have := type4_poly hc' h3 h1 hb; linarith [mul_comm a b, mul_comm b c, mul_comm a c]
  · have := type4_poly ha' h3 h2 hb; linarith [mul_comm a b, mul_comm b c, mul_comm a c]
  · have := type4_poly ha' h1 h2 hc; linarith [mul_comm a b, mul_comm b c, mul_comm a c]
  · have := type4_poly ha' h1 h2 hc; linarith [mul_comm a b, mul_comm b c, mul_comm a c]

end ColourFormal

#print axioms ColourFormal.type3
#print axioms ColourFormal.type4_poly
#print axioms ColourFormal.type4_three
