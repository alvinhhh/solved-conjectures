import AllocCases
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SeriesAllocation
open Set Filter Topology CriticalDirection

open MeasureTheory

def component (μ : Measure ℝ) (t : ℝ) := μ.real (Iic t)

def site (a : ℕ) (t : ℝ) : Set (Fin a → ℝ) := Set.pi univ (fun _ => Iic t)

def series (a b : ℕ) (μ : Measure ℝ) (t : ℝ) :=
  ((Measure.pi (fun _ : Fin a => μ)).prod (Measure.pi (fun _ : Fin b => μ))).real
    ((site a t)ᶜ ×ˢ (site b t)ᶜ)ᶜ

theorem site_probability (a : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    (Measure.pi (fun _ : Fin a => μ)).real (site a t) = component μ t ^ a := by
  simp only [site, component, measureReal_def]
  rw [Measure.pi_pi, ENNReal.toReal_prod]
  simp

theorem series_failure (a b : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    series a b μ = failure a b ∘ component μ := by
  funext t
  have hm (n : ℕ) : MeasurableSet (site n t) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Iic)
  unfold series
  rw [probReal_compl_eq_one_sub ((hm a).compl.prod (hm b).compl)]
  simp only [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  change 1 - (Measure.pi (fun _ : Fin a => μ)).real (site a t)ᶜ *
    (Measure.pi (fun _ : Fin b => μ)).real (site b t)ᶜ = _
  rw [probReal_compl_eq_one_sub (hm a), probReal_compl_eq_one_sub (hm b),
    site_probability, site_probability]
  rfl

theorem component_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] : Monotone (component μ) :=
  fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)

theorem series_deriv (a b : ℕ) {μ : Measure ℝ} [IsProbabilityMeasure μ] {t : ℝ}
    (ht : DifferentiableAt ℝ (component μ) t) :
    deriv (series a b μ) t = pdf a b (component μ t) * deriv (component μ) t := by
  rw [series_failure]
  exact ((failure_diff a b (component μ t)).comp t ht.hasDerivAt).deriv

def uniform : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)

theorem uniform_prob : IsProbabilityMeasure uniform := by
  refine ⟨?_⟩
  unfold uniform
  rw [Measure.restrict_apply_univ, Real.volume_Ioc]
  simp

theorem uniform_local {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    component uniform =ᶠ[𝓝 x] (fun z => z) := by
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
  have he : Iic t ∩ Ioc (0:ℝ) 1 = Ioc 0 t := by
    ext z
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans ht.2.le⟩⟩
  simp only [component, uniform, measureReal_def]
  rw [Measure.restrict_apply measurableSet_Iic, he, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal ht.1.le]

#print axioms component
#print axioms site
#print axioms series
#print axioms site_probability
#print axioms series_failure
#print axioms component_mono
#print axioms series_deriv
#print axioms uniform
#print axioms uniform_prob
#print axioms uniform_local
end SeriesAllocation
