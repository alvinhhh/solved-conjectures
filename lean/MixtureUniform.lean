import MixtureModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section

namespace DisjointMixture

open MeasureTheory Set

def unitLaw (a : ℝ) : Measure ℝ := volume.restrict (Ioc a (a + 1))

instance unit_prob (a : ℝ) : IsProbabilityMeasure (unitLaw a) := by
  refine ⟨?_⟩
  change (volume.restrict (Ioc a (a + 1))) univ = 1
  rw [Measure.restrict_apply_univ, Real.volume_Ioc]
  simp

theorem unit_ae (a : ℝ) : ∀ᵐ x ∂unitLaw a, x ∈ Ioc a (a + 1) := by
  exact ae_restrict_mem measurableSet_Ioc

theorem unit_integrable (a : ℝ) : Integrable (fun x : ℝ => x) (unitLaw a) := by
  change IntegrableOn (fun x : ℝ => x) (Ioc a (a + 1)) volume
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : a ≤ a + 1)).mp
    (continuous_id.intervalIntegrable a (a + 1))

theorem unit_average (a : ℝ) : average (unitLaw a) = a + 1 / 2 := by
  change (∫ x in Ioc a (a + 1), x) = a + 1 / 2
  rw [← intervalIntegral.integral_of_le (by linarith : a ≤ a + 1),
    integral_id]
  ring

private theorem unit_tail_set (a x : ℝ) :
    Ioi x ∩ Ioc a (a + 1) = Ioc (max a x) (a + 1) := by
  ext u
  simp only [mem_inter_iff, mem_Ioi, mem_Ioc, max_lt_iff]
  constructor
  · rintro ⟨hxu, hau, hub⟩
    exact ⟨⟨hau, hxu⟩, hub⟩
  · rintro ⟨⟨hau, hxu⟩, hub⟩
    exact ⟨hxu, hau, hub⟩

private theorem unit_S_all (a x : ℝ) :
    S (unitLaw a) x = max (a + 1 - max a x) 0 := by
  unfold S unitLaw
  rw [measureReal_restrict_apply measurableSet_Ioi, unit_tail_set, Real.volume_real_Ioc]

theorem unit_S {a x : ℝ} (h : x ≤ a + 1) :
    S (unitLaw a) x = a + 1 - max a x := by
  have hm : max a x ≤ a + 1 := max_le (by linarith) h
  rw [unit_S_all, max_eq_left (sub_nonneg.mpr hm)]

private theorem unit_age_lt {a x : ℝ} (hx : 0 < S (unitLaw a) x) :
    x < a + 1 := by
  by_contra h
  have hxa : a + 1 ≤ x := le_of_not_gt h
  have hm : a + 1 - max a x ≤ 0 := by
    have hxm : x ≤ max a x := le_max_right a x
    linarith
  rw [unit_S_all, max_eq_right hm] at hx
  exact (lt_irrefl 0) hx

private theorem unit_tail_integral (a x : ℝ) (h : x ≤ a + 1) :
    (∫ u in Ioi x, u - x ∂unitLaw a) =
      (a + 1 - max a x) * ((max a x + (a + 1)) / 2 - x) := by
  have hm : max a x ≤ a + 1 := max_le (by linarith) h
  calc
    (∫ u in Ioi x, u - x ∂unitLaw a) =
        ∫ u in Ioc (max a x) (a + 1), u - x := by
      change (∫ u, u - x ∂(volume.restrict (Ioc a (a + 1))).restrict (Ioi x)) = _
      rw [Measure.restrict_restrict measurableSet_Ioi, unit_tail_set]
    _ = ((a + 1) ^ 2 - (max a x) ^ 2) / 2 - (a + 1 - max a x) * x := by
      rw [← intervalIntegral.integral_of_le hm,
        intervalIntegral.integral_sub
          ((show Continuous (fun u : ℝ => u) from continuous_id).intervalIntegrable (max a x) (a + 1))
          ((continuous_const : Continuous (fun _ : ℝ => x)).intervalIntegrable
            (max a x) (a + 1)),
        integral_id, intervalIntegral.integral_const, smul_eq_mul]
    _ = (a + 1 - max a x) * ((max a x + (a + 1)) / 2 - x) := by ring

private theorem unit_residual {a x : ℝ} (hx : 0 < x) (h : x < a + 1) :
    residual (unitLaw a) x = (max a x + (a + 1)) / (2 * x) - 1 := by
  have hm : max a x < a + 1 := max_lt (by linarith) h
  have hs : a + 1 - max a x ≠ 0 := ne_of_gt (sub_pos.mpr hm)
  rw [residual, unit_tail_integral a x h.le, unit_S h.le]
  field_simp [ne_of_gt hx, hs]

theorem unit_DGMRL {a : ℝ} (ha : 0 ≤ a) : DGMRL (unitLaw a) := by
  intro x hx y hy hxy
  have hxpos : 0 < x := hx.1
  have hypos : 0 < y := hy.1
  have hxb : x < a + 1 := unit_age_lt hx.2
  have hyb : y < a + 1 := unit_age_lt hy.2
  have hb : 0 ≤ a + 1 := add_nonneg ha zero_le_one
  rw [unit_residual hxpos hxb, unit_residual hypos hyb]
  suffices hratio : (max a y + (a + 1)) / (2 * y) ≤
      (max a x + (a + 1)) / (2 * x) by linarith
  apply (div_le_div_iff₀ (by linarith : 0 < 2 * y) (by linarith : 0 < 2 * x)).mpr
  by_cases hya : y ≤ a
  · have hxa : x ≤ a := hxy.trans hya
    rw [max_eq_left hya, max_eq_left hxa]
    have hmul : (a + (a + 1)) * x ≤ (a + (a + 1)) * y :=
      mul_le_mul_of_nonneg_left hxy (by linarith)
    nlinarith
  · have hay : a ≤ y := (lt_of_not_ge hya).le
    rw [max_eq_right hay]
    by_cases hxa : x ≤ a
    · rw [max_eq_left hxa]
      have hmul : x * y ≤ a * y := mul_le_mul_of_nonneg_right hxa hypos.le
      have hshift : (a + 1) * x ≤ (a + 1) * y :=
        mul_le_mul_of_nonneg_left hxy hb
      nlinarith
    · have hax : a ≤ x := (lt_of_not_ge hxa).le
      rw [max_eq_right hax]
      have hshift : (a + 1) * x ≤ (a + 1) * y :=
        mul_le_mul_of_nonneg_left hxy hb
      nlinarith

#print axioms unitLaw
#print axioms unit_prob
#print axioms unit_ae
#print axioms unit_integrable
#print axioms unit_average
#print axioms unit_S
#print axioms unit_DGMRL

end DisjointMixture
