import PowerWitness
import PowerOrder
import PowerRound
import PowerError
import PowerCut
import Mathlib.Analysis.Real.Sqrt

/-! The lower estimate holds with two symbols at every length.
The function w supplies letters, and only the first n are counted. -/
namespace RationalPower

private theorem small {φ : ℝ} (hhi : φ < 5/3) {n : ℕ} (hn : n < 25) :
    ∃ w : Bits, φ/14 * (n:ℝ)^2 ≤ (rp w n : ℝ) + n := by
  have hφ := mul_le_mul_of_nonneg_right hhi.le (sq_nonneg (n:ℝ))
  by_cases h : 9 ≤ n
  · obtain ⟨w, hw⟩ := short_construction h
    have hw' : 3*(n:ℝ) ≤ (rp w n : ℝ) + 18 := by exact_mod_cast hw
    have h₁ : 9 ≤ (n:ℝ) := by exact_mod_cast h
    have h₂ : (n:ℝ) ≤ 24 := by exact_mod_cast (by omega : n ≤ 24)
    refine ⟨w, ?_⟩
    linarith only [hw', hφ, h₁, mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  · let w : Bits := fun _ => false
    have h₁ : (n:ℝ) ≤ 8 := by exact_mod_cast (by omega : n ≤ 8)
    have h₂ : (0:ℝ) ≤ n := Nat.cast_nonneg n
    refine ⟨w, ?_⟩
    linarith only [hφ, h₂, mul_le_mul_of_nonneg_right h₁ h₂, Nat.cast_nonneg (α := ℝ) (rp w n)]

/-- A binary word with at least φ n² / 14 − n distinct rational power factors. -/
theorem binary_lower (n : ℕ) :
    ∃ w : Bits, ((1 + Real.sqrt 5) / 2) / 14 * (n:ℝ)^2 ≤ (rp w n : ℝ) + n := by
  let φ := (1 + Real.sqrt 5) / 2
  have h₀ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have h₁ := Real.sqrt_nonneg 5
  have hφ : φ^2 = φ+1 := by unfold φ; linarith only [h₀]
  have hlo : 8/5 < φ := by unfold φ; nlinarith only [h₀, h₁]
  have hhi : φ < 5/3 := by unfold φ; nlinarith only [h₀, h₁]
  by_cases hn : 25 ≤ n
  · obtain ⟨r,F,H,hr,hF,h₁',h₂,h₃,h₄,h₅,hp⟩ := choose_order hn
    obtain ⟨m,hm,hfit,hm2,hz⟩ := choose_width hn hF h₁' h₂ h₃ h₄ h₅ hlo hhi
    rw [← hp m hm] at hfit hz
    obtain ⟨w,hw⟩ := construction hm hr hfit
    exact ⟨w, analytic_bound (r := r) hm rfl rfl hfit hm2 hw hφ hlo hhi hz⟩
  · exact small hhi (by omega)

end RationalPower
