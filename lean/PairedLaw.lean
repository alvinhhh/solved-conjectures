import PairedGrid
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
For two independent identically distributed observations, take the larger
first coordinate and the smaller second coordinate. There are TP₂ input densities
for which the resulting law has no measurable TP₂ density.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace PairedDensity

def law (f : ℝ × ℝ → ℝ≥0∞) : Measure (ℝ × ℝ) :=
  ((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity f

theorem law_rect {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    law f (A ×ˢ B) = mass f A B := by
  rw [law, withDensity_apply f (hA.prod hB), setLIntegral_prod f hf.aemeasurable]
  rfl

theorem law_prob {f : ℝ × ℝ → ℝ≥0∞} (hd : Density f) :
    IsProbabilityMeasure (law f) := by
  constructor
  have h := law_rect hd.1 MeasurableSet.univ MeasurableSet.univ
  rw [univ_prod_univ, hd.2] at h
  exact h

def opposites (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
  (max z.1.1 z.2.1, min z.1.2 z.2.2)

theorem measurable_opposites : Measurable opposites := by
  exact ((measurable_fst.comp measurable_fst).max
    (measurable_fst.comp measurable_snd)).prodMk
    ((measurable_snd.comp measurable_fst).min (measurable_snd.comp measurable_snd))

theorem tail_map {f : ℝ × ℝ → ℝ≥0∞} (hf : Density f) (x y : ℝ) :
    ((Measure.map opposites ((law f).prod (law f))) (Iic x ×ˢ Ioi y)).toReal =
      (tail f x y)^2 := by
  let _ := law_prob hf
  have pre : opposites ⁻¹' (Iic x ×ˢ Ioi y) = (Iic x ×ˢ Ioi y) ×ˢ (Iic x ×ˢ Ioi y) := by
    ext z
    simp only [mem_preimage, opposites, mem_prod, mem_Iic, mem_Ioi, max_le_iff, lt_min_iff]
    exact and_and_and_comm
  rw [Measure.map_apply measurable_opposites (measurableSet_Iic.prod measurableSet_Ioi),
    pre, Measure.prod_prod, law_rect hf.1 measurableSet_Iic measurableSet_Ioi,
    ENNReal.toReal_mul, pow_two]
  rfl

theorem sorted_failure :
    ∃ f : ℝ × ℝ → ℝ≥0∞, Density f ∧ TP f ∧ IsProbabilityMeasure (law f) ∧
      ¬ ∃ g : ℝ × ℝ → ℝ≥0∞, Density g ∧ TP g ∧
        law g = Measure.map opposites ((law f).prod (law f)) := by
  obtain ⟨f, hd, hp, bad⟩ := obstruction
  refine ⟨f, hd, hp, law_prob hd, ?_⟩
  rintro ⟨g, hg, ht, he⟩
  refine bad ⟨g, hg, ht, ?_⟩
  intro x y
  rw [← tail_map hd x y, ← he, law_rect hg.1 measurableSet_Iic measurableSet_Ioi]
  rfl

#print axioms law
#print axioms law_rect
#print axioms law_prob
#print axioms opposites
#print axioms measurable_opposites
#print axioms tail_map
#print axioms sorted_failure
end PairedDensity
