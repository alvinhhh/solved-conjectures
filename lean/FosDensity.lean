import FosNarrow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The law of the unnormalized affine sample and a pointwise density bound. -/

namespace Fos
open MeasureTheory
open scoped ENNReal
noncomputable section

/-- A representative of the density, including both endpoints. -/
def rawPDF : ℝ → ℝ := (Set.Icc 1 (1 + eps)).indicator (fun _ => 1024)

private theorem measurable_raw : Measurable raw :=
  (measurable_const_add (1 : ℝ)).comp (measurable_const_mul eps)

private theorem raw_preimage : raw ⁻¹' Set.Icc 1 (1 + eps) = Set.Icc (0 : ℝ) 1 := by
  ext x
  simp only [Set.mem_preimage, Set.mem_Icc, raw, eps]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

private theorem affine_volume : volume.map raw = (1024 : ℝ≥0∞) • (volume : Measure ℝ) := by
  have he : eps ≠ 0 := by norm_num [eps]
  have hc : ENNReal.ofReal |eps⁻¹| = 1024 := by norm_num [eps]
  change volume.map (((1 : ℝ) + ·) ∘ (eps * ·)) = _
  rw [← Measure.map_map (measurable_const_add (1 : ℝ)) (measurable_const_mul eps),
    Real.map_volume_mul_left he, hc, map_add_left_eq_self]

theorem raw_uniform :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).map raw =
      (1024 : ℝ≥0∞) • volume.restrict (Set.Icc 1 (1 + eps)) := by
  rw [← raw_preimage, ← Measure.restrict_map measurable_raw measurableSet_Icc,
    affine_volume, Measure.restrict_smul]

theorem raw_density :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).map raw =
      volume.withDensity (fun x => ENNReal.ofReal (rawPDF x)) := by
  have h : (fun x => ENNReal.ofReal (rawPDF x)) =
      (Set.Icc 1 (1 + eps)).indicator (fun _ => (1024 : ℝ≥0∞)) := by
    funext x
    by_cases hx : x ∈ Set.Icc 1 (1 + eps) <;> simp [rawPDF, hx]
  rw [raw_uniform, h, withDensity_indicator measurableSet_Icc, withDensity_const]

theorem raw_envelope (x : ℝ) : 0 ≤ rawPDF x ∧ rawPDF x ≤ 4096 * (1/2 : ℝ)^x := by
  by_cases hx : x ∈ Set.Icc 1 (1 + eps)
  · rw [rawPDF, Set.indicator_of_mem hx]
    refine ⟨by norm_num, ?_⟩
    have hx₂ : x ≤ 2 := hx.2.trans (by norm_num [eps])
    calc
      (1024 : ℝ) = 4096 * (1/2 : ℝ)^(2 : ℝ) := by rw [Real.rpow_two]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hx₂) (by norm_num)
  · rw [rawPDF, Set.indicator_of_notMem hx]
    exact ⟨le_rfl, by positivity⟩

theorem raw_probability :
    IsProbabilityMeasure ((volume.restrict (Set.Icc (0 : ℝ) 1)).map raw) := by
  constructor
  rw [Measure.map_apply measurable_raw MeasurableSet.univ]
  simp [Real.volume_Icc]

theorem raw_support :
    ∀ᵐ x ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).map raw), 1 ≤ x ∧ x ≤ 1 + eps := by
  rw [raw_uniform]
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

theorem raw_null_singletons :
    NullSingletonClass ((volume.restrict (Set.Icc (0 : ℝ) 1)).map raw) := by
  rw [raw_uniform]
  exact ⟨fun _ => by simp⟩

end
end Fos

#print axioms Fos.raw_uniform
#print axioms Fos.raw_density
#print axioms Fos.raw_envelope
#print axioms Fos.raw_probability
#print axioms Fos.raw_support
#print axioms Fos.raw_null_singletons
#print axioms Fos.rawPDF
