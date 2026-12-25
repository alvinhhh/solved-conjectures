import PowersReflect
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace PowerLaw

open Set Filter Real
open scoped Topology

open MeasureTheory ProbabilityTheory

/-- All tested nonzero powers have unimodal laws. The zero power is constant. -/
def Good (μ : Measure ℝ) (E : Set ℝ) : Prop :=
  ∀ r ∈ E, r ≠ 0 → Unimodal (μ.map (fun x : ℝ => x^r))

/-- The translates of each bounded interval have log-concave masses. -/
def IntervalLC (ν : Measure ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → LC (fun x => ν.real (Ioc x (x+h)))

theorem window_law (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    LogWindows (cdf ν) ↔ IntervalLC ν := by
  unfold LogWindows IntervalLC
  apply forall_congr'
  intro h
  apply forall_congr'
  intro hh
  rw [show window (cdf ν) h = fun x => ν.real (Ioc x (x+h)) by
    funext x; exact mass_window ν x hh]

theorem real_power (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hp : ∀ᵐ x ∂μ, 0 < x) {r : ℝ} (hr : r ≠ 0) :
    Unimodal (μ.map (fun x : ℝ => x^r)) ↔ Modal (axis r) (cdf (μ.map log)) := by
  rw [← axis_law _ hr, Measure.map_map (continuous_axis r).measurable Real.measurable_log]
  by_cases h : 0 < r
  · have eq : μ.map (fun x : ℝ => x^r) = μ.map (axis r ∘ log) := by
      apply Measure.map_congr
      filter_upwards [hp] with x hx
      simp only [Function.comp_apply, axis, ite_eq_left h, rpow_def_of_pos hx, mul_comm (log x)]
    rw [eq]
  · have eq : (μ.map (fun x : ℝ => x^r)).map (fun x => -x) = μ.map (axis r ∘ log) := by
      have hm : Measurable (fun x : ℝ => x^r) := measurable_id.pow_const r
      rw [Measure.map_map measurable_neg hm]
      apply Measure.map_congr
      filter_upwards [hp] with x hx
      simp only [Function.comp_apply, axis, ite_eq_right h, rpow_def_of_pos hx, mul_comm (log x)]
    rw [← eq, reflect_iff]

theorem dense_powers_iff {E : Set ℝ} (he : Tests E)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hp : ∀ᵐ x ∂μ, 0 < x) :
    Good μ E ↔ IntervalLC (μ.map log) := by
  rw [← window_law, ← test_equivalence he (monotone_cdf _) (cdf _).right_continuous]
  unfold Good Powers
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hr => real_power μ hp hr

theorem all_powers_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] (hp : ∀ᵐ x ∂μ, 0 < x) :
    (∀ r : ℝ, r ≠ 0 → Unimodal (μ.map (fun x : ℝ => x^r))) ↔ IntervalLC (μ.map log) := by
  simpa only [Good, mem_univ, forall_const] using dense_powers_iff all_tests μ hp

theorem rational_suffices (μ : Measure ℝ) [IsProbabilityMeasure μ] (hp : ∀ᵐ x ∂μ, 0 < x) :
    (∀ r : ℚ, r ≠ 0 → Unimodal (μ.map (fun x : ℝ => x^(r:ℝ)))) ↔
    (∀ r : ℝ, r ≠ 0 → Unimodal (μ.map (fun x : ℝ => x^r))) := by
  rw [all_powers_iff μ hp, ← dense_powers_iff rational_tests μ hp]
  constructor
  · rintro h _ ⟨r,rfl⟩ hr
    exact h r (by exact_mod_cast hr)
  · intro h r hr
    exact h _ ⟨r,rfl⟩ (by exact_mod_cast hr)


end PowerLaw

#print axioms PowerLaw.Good
#print axioms PowerLaw.IntervalLC
#print axioms PowerLaw.window_law
#print axioms PowerLaw.real_power
#print axioms PowerLaw.dense_powers_iff
#print axioms PowerLaw.all_powers_iff
#print axioms PowerLaw.rational_suffices
