import HungBox
import HungSplit
import HungIntegrable

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace HungSample
open MeasureTheory Finset Set
open scoped Classical

variable {k : ℕ}

/-- Conditional on one observation, each other coordinate occupies a prescribed side. -/
theorem one_integral (s : Finset (Fin k)) (j : Fin (k+1))
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x, (oneCell s j).indicator (fun z => f (z j)) x ∂sample unitLaw (k+1)) =
      ∫ t in (0:ℝ)..1, f t * (t ^ s.card * (1-t)^(k-s.card)) := by
  let g : ℝ → (Fin k → ℝ) → ℝ := fun t => (box s t t).indicator (fun _ => f t)
  have hi : Integrable ((oneCell s j).indicator (fun z => f (z j))) (sample unitLaw (k+1)) :=
    (cube_cont_integrable (hf.comp (continuous_apply j))).indicator (oneCell_meas s j)
  refine (split_unit j g hi).trans ?_
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro t ht
  exact box_integral s (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht) (f t)

private theorem lower_interval {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (K : ℝ → ℝ) :
    (∫ u in (0:ℝ)..1, (Iio t).indicator K u) = ∫ u in (0:ℝ)..t, K u := by
  have he : Iio t ∩ Ioc (0:ℝ) 1 = Ioo 0 t := by
    ext u
    exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,(h.2.trans ht.2).le⟩⟩
  rw [intervalIntegral.integral_of_le zero_le_one, integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, he, intervalIntegral.integral_of_le ht.1.le,
    integral_Ioc_eq_integral_Ioo]

private theorem lower_integral (s : Finset (Fin k)) (l : Fin (k+1))
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ y, {z : Fin (k+1) → ℝ | z l < t ∧ (fun b => z (l.succAbove b)) ∈ box s (z l) t}.indicator
      (fun z => f (z l)) y ∂sample unitLaw (k+1)) =
      ∫ u in (0:ℝ)..t, f u * (u ^ s.card * (1-t)^(k-s.card)) := by
  let g : ℝ → (Fin k → ℝ) → ℝ :=
    fun u => {z | u < t ∧ z ∈ box s u t}.indicator (fun _ => f u)
  have hi := (cube_cont_integrable (hf.comp (continuous_apply l))).indicator (lowerCell_meas s l t)
  refine (split_unit l g hi).trans ?_
  let K : ℝ → ℝ := fun u => ∫ y, (box s u t).indicator (fun _ => f u) y ∂sample unitLaw k
  have eq : (fun u => ∫ y, g u y ∂sample unitLaw k) = (Iio t).indicator K := by
    funext u
    by_cases h : u < t
    · simp [g, K, Set.indicator, h]
    · simp [g, Set.indicator, h]
  change (∫ u in (0:ℝ)..1, (fun a => ∫ y, g a y ∂sample unitLaw k) u) = _
  rw [eq, lower_interval ht]
  apply intervalIntegral.integral_congr_Ioo_of_le ht.1.le
  intro u hu
  exact box_integral s ⟨hu.1.le, (hu.2.trans ht.2).le⟩ (Ioo_subset_Icc_self ht) (f u)

/-- Remove the upper observation first, then its immediate predecessor. -/
theorem pair_integral (s : Finset (Fin k)) (j : Fin (k+2)) (l : Fin (k+1))
    {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    (∫ x, (pairCell s j l).indicator (fun z => f (z (j.succAbove l)) (z j)) x
        ∂sample unitLaw (k+2)) =
      ∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..t, f u t * (u ^ s.card * (1-t)^(k-s.card)) := by
  let g : ℝ → (Fin (k+1) → ℝ) → ℝ :=
    fun t => {z | z l < t ∧ (fun b => z (l.succAbove b)) ∈ box s (z l) t}.indicator
      (fun z => f (z l) t)
  have hc : Continuous (fun z : Fin (k+2) → ℝ => f (z (j.succAbove l)) (z j)) :=
    hf.comp (show Continuous (fun z : Fin (k+2) → ℝ => (z (j.succAbove l), z j)) from (continuous_apply _).prodMk (continuous_apply _))
  have hi := (cube_cont_integrable hc).indicator (pairCell_meas s j l)
  refine (split_unit j g hi).trans ?_
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro t ht
  exact lower_integral s l ht (f := fun u => f u t) (hf.comp (continuous_id.prodMk continuous_const))

end HungSample
