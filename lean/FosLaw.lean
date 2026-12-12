import FosGame
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-! Conditional means of the raw uniform weights at a sample rank. -/

namespace Fos
open MeasureTheory

theorem raw_strictMono : StrictMono raw := by
  intro a b hab
  exact add_lt_add_right (mul_lt_mul_of_pos_left hab (show 0 < eps by unfold eps; positivity)) 1

/-- Equally weighted conditional means below and above the raw threshold at z. -/
noncomputable def conditionalMix (z : ℝ) : ℝ :=
  (((∫ u in (0:ℝ)..z, raw u) / z) + ((∫ u in z..(1:ℝ), raw u) / (1-z))) / 2

private theorem raw_mean (a b : ℝ) (hab : a < b) :
    (∫ u in a..b, raw u) / (b-a) = (raw a + raw b) / 2 := by
  have hi : IntervalIntegrable (fun u : ℝ => eps * u) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  apply (div_eq_iff (sub_pos.mpr hab).ne').mpr
  unfold raw
  rw [intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    integral_id]
  ring

theorem mix_eq (z : ℝ) (hz : z ∈ Set.Ioo (0:ℝ) 1) : mix z = conditionalMix z := by
  have lower := raw_mean 0 z hz.1
  rw [sub_zero] at lower
  rw [conditionalMix, lower, raw_mean z 1 hz.2]
  unfold mix raw
  ring

theorem cube_interior (n : ℕ) : ∀ᵐ y ∂cube n, ∀ i, y i ∈ Set.Ioo (0:ℝ) 1 := by
  let μ := volume.restrict (Set.Icc (0:ℝ) 1)
  have h : ∀ᵐ x ∂μ, x ∈ Set.Ioo (0:ℝ) 1 := by
    unfold μ
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  refine ae_all_iff.mpr fun i => ?_
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => μ) i).ae h

theorem prediction_eq (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    prediction n k = ∫ y, raw (rankValue y k) / ((n:ℝ) * conditionalMix (rankValue y k)) ∂cube n := by
  unfold prediction
  apply integral_congr_ae
  filter_upwards [cube_injective n, cube_interior n] with y hy hint
  obtain ⟨i, hi, _⟩ := unique_rank y hy k hk hkn
  rw [rank_value y hy k i hi, mix_eq (y i) (hint i)]

end Fos

#print axioms Fos.raw_strictMono
#print axioms Fos.mix_eq
#print axioms Fos.cube_interior
#print axioms Fos.prediction_eq
#print axioms Fos.conditionalMix
