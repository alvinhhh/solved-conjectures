import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option warningAsError true

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace WrapWeak

variable {X : Type*} [MetricSpace X]

private def tailSet (Γ : ℕ → X → ℝ) (c : ℝ) (k : ℕ) : Set X :=
  closure {x | Tendsto (fun i => Γ i x) atTop (𝓝 0) ∧ ∃ j ≥ k, c ≤ Γ j x}

private theorem iInter_tailSet_eq_empty (Γ : ℕ → X → ℝ)
    (hΓ : ∀ i x y, |Γ i x - Γ i y| ≤ 2 * dist x y) {c : ℝ} (hc : 0 < c) :
    (⋂ k, tailSet Γ c k) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr ?_
  intro x hx
  have near (k : ℕ) : ∃ y : X,
      (Tendsto (fun i => Γ i y) atTop (𝓝 0) ∧ ∃ j ≥ k, c ≤ Γ j y) ∧
      dist x y < c / 8 :=
    Metric.mem_closure_iff.mp (mem_iInter.mp hx k) (c / 8) (by linarith)
  -- Fix one nearby point first, so its convergence gives a single cutoff.
  obtain ⟨y, ⟨hy, _⟩, hxy⟩ := near 0
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hy.eventually_lt_const (show 0 < c / 2 by linarith))
  obtain ⟨z, ⟨_, j, hkj, hjz⟩, hxz⟩ := near k
  have hjy : Γ j y < c / 2 := hk j hkj
  have h₁ := (abs_le.mp (hΓ j x y)).2
  have h₂ := (abs_le.mp (hΓ j x z)).1
  linarith only [hxy, hxz, hjy, hjz, h₁, h₂]

variable [MeasurableSpace X] [BorelSpace X]

/-- A persistent positive mass of excursions among points where the observables
converge to zero rules out every weakly convergent subsequence. -/
theorem no_weakly_convergent_subsequence (Γ : ℕ → X → ℝ)
    (hΓ : ∀ i x y, |Γ i x - Γ i y| ≤ 2 * dist x y)
    (μ : ℕ → ProbabilityMeasure X) {c : ℝ} {q : ℝ≥0∞} (hc : 0 < c) (hq : 0 < q)
    (hmass : ∀ᶠ n in atTop, q ≤ (μ n : Measure X)
      {x | Tendsto (fun i => Γ i x) atTop (𝓝 0) ∧ c ≤ Γ n x})
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (ν : ProbabilityMeasure X) :
    ¬ Tendsto (μ ∘ φ) atTop (𝓝 ν) := by
  intro hlim
  have hclosed (k : ℕ) : IsClosed (tailSet Γ c k) := isClosed_closure
  have hanti : Antitone (tailSet Γ c) := by
    intro k l hkl
    apply closure_mono
    rintro x ⟨hx, j, hlj, hj⟩
    exact ⟨hx, j, hkl.trans hlj, hj⟩
  have hlower (k : ℕ) : q ≤ (ν : Measure X) (tailSet Γ c k) := by
    have hev : ∀ᶠ n in atTop, q ≤ (μ n : Measure X) (tailSet Γ c k) := by
      filter_upwards [hmass, eventually_ge_atTop k] with n hn hkn
      refine hn.trans (measure_mono ?_)
      rintro x ⟨hx, hnx⟩
      exact subset_closure ⟨hx, n, hkn, hnx⟩
    refine le_trans ?_ (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim (hclosed k))
    exact le_limsup_of_frequently_le (hφ.tendsto_atTop.eventually hev).frequently
  have hcont := tendsto_measure_iInter_atTop (μ := (ν : Measure X))
    (fun k => (hclosed k).measurableSet.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [iInter_tailSet_eq_empty Γ hΓ hc, measure_empty] at hcont
  exact hq.not_ge (ge_of_tendsto hcont (Eventually.of_forall hlower))

/-- For a space of bounded functions with the supremum metric, take
`ev x t = x t`. Only the pointwise bound by the metric is needed. -/
theorem no_weakly_convergent_subsequence_of_evaluation {T : Type*}
    (ev : X → T → ℝ) (hev : ∀ x y t, |ev x t - ev y t| ≤ dist x y)
    (t : ℕ → T) (a : T) (μ : ℕ → ProbabilityMeasure X)
    {c : ℝ} {q : ℝ≥0∞} (hc : 0 < c) (hq : 0 < q)
    (hmass : ∀ᶠ n in atTop, q ≤ (μ n : Measure X)
      {x | Tendsto (fun i => ev x (t i) - ev x a) atTop (𝓝 0) ∧ c ≤ ev x (t n) - ev x a})
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (ν : ProbabilityMeasure X) :
    ¬ Tendsto (μ ∘ φ) atTop (𝓝 ν) := by
  refine no_weakly_convergent_subsequence (fun i x => ev x (t i) - ev x a) ?_
    μ hc hq hmass φ hφ ν
  intro i x y
  obtain ⟨hl, hu⟩ := abs_le.mp (hev x y (t i))
  obtain ⟨hl', hu'⟩ := abs_le.mp (hev x y a)
  exact abs_le.mpr ⟨by linarith only [hl, hu'], by linarith only [hu, hl']⟩

#print axioms no_weakly_convergent_subsequence
#print axioms no_weakly_convergent_subsequence_of_evaluation

end WrapWeak
