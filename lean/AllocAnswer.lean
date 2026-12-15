import AllocProduct
import Mathlib.Analysis.Calculus.LocalExtr.Basic

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SeriesAllocation
open Set Filter Topology CriticalDirection

open MeasureTheory

/-- Cross-multiplied density order at points of differentiability of the component CDF. -/
def SystemOrder (a b c d : ℕ) (μ : Measure ℝ) : Prop :=
  ∀ x y : ℝ, x ≤ y → DifferentiableAt ℝ (component μ) x →
    DifferentiableAt ℝ (component μ) y →
    deriv (series c d μ) x * deriv (series a b μ) y ≤
      deriv (series c d μ) y * deriv (series a b μ) x

theorem inside {μ : Measure ℝ} [IsProbabilityMeasure μ] {t : ℝ}
    (ht : deriv (component μ) t ≠ 0) : component μ t ∈ Ioo (0:ℝ) 1 := by
  constructor
  · by_contra! hk
    have h : IsLocalMin (component μ) t :=
      Filter.Eventually.of_forall fun _ => hk.trans measureReal_nonneg
    exact ht h.deriv_eq_zero
  · by_contra! hk
    have h : IsLocalMax (component μ) t := by
      refine Filter.Eventually.of_forall fun z => le_trans ?_ hk
      exact (measureReal_mono (subset_univ (Iic z))).trans (probReal_univ.le)
    exact ht h.deriv_eq_zero

theorem transfer {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (h : Ordered a b c d)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] : SystemOrder a b c d μ := by
  intro x y hxy hx hy
  rw [series_deriv c d hx, series_deriv a b hy, series_deriv c d hy, series_deriv a b hx]
  by_cases ex : deriv (component μ) x = 0
  · simp [ex]
  by_cases ey : deriv (component μ) y = 0
  · simp [ey]
  have hi := h (inside ex) (inside ey) (component_mono μ hxy)
  rw [div_le_div_iff₀ (pdf_positive ha hb (inside ex)) (pdf_positive ha hb (inside ey))] at hi
  have hn (z : ℝ) : 0 ≤ deriv (component μ) z := (component_mono μ).deriv_nonneg
  linarith only [mul_le_mul_of_nonneg_right hi (mul_nonneg (hn x) (hn y))]

theorem uniform_iff {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) :
    SystemOrder a b c d uniform ↔ Ordered a b c d := by
  let _ := uniform_prob
  refine ⟨?_, fun h => transfer ha hb h uniform⟩
  intro h x hx y hy hxy
  have normal {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt (component uniform) 1 t :=
    (hasDerivAt_id' t).congr_of_eventuallyEq (uniform_local ht)
  have dx := (normal hx).differentiableAt
  have dy := (normal hy).differentiableAt
  have hi := h x y hxy dx dy
  rw [series_deriv c d dx, series_deriv a b dy, series_deriv c d dy, series_deriv a b dx,
    (normal hx).deriv, (normal hy).deriv, (uniform_local hx).eq_of_nhds,
    (uniform_local hy).eq_of_nhds] at hi
  rw [div_le_div_iff₀ (pdf_positive ha hb hx) (pdf_positive ha hb hy)]
  simpa only [mul_one] using hi

theorem exact_test {a b c : ℕ} (ha : 0 < a) (hab : a ≤ b) (hac : a ≤ c) :
    (∀ d : ℕ, c ≤ d → a+b ≤ c+d →
      ∀ μ : Measure ℝ, IsProbabilityMeasure μ → SystemOrder a b c d μ) ↔ Test a b c := by
  rw [← criterion ha hab hac]
  exact ⟨fun h d hcd hs => (uniform_iff ha (ha.trans_le hab)).mp (h d hcd hs uniform uniform_prob),
    fun h d hcd hs μ _ => transfer ha (ha.trans_le hab) (h d hcd hs) μ⟩

theorem first_clause {a c d : ℕ} (ha : 0 < a) (hac : a ≤ c) (hcd : c ≤ d)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] : SystemOrder a a c d μ :=
  transfer ha ha (equal_start ha hac hcd) μ

theorem eventually_uniform {a b c : ℕ} (ha : 0 < a) (hab : a ≤ b) (hac : a ≤ c)
    (h : ¬ Test a b c) :
    ∀ᶠ d : ℕ in atTop, c ≤ d ∧ a+b ≤ c+d ∧ ¬ SystemOrder a b c d uniform := by
  filter_upwards [eventually_fails ha hab hac h] with d hd
  exact ⟨hd.1, hd.2.1, mt (uniform_iff ha (ha.trans_le hab)).mp hd.2.2⟩

theorem counterexample : ¬ SystemOrder (12+1) (20+1) (13+1) (40+1) uniform :=
  mt (uniform_iff (by decide) (by decide)).mp literal_failure

#print axioms SystemOrder
#print axioms inside
#print axioms transfer
#print axioms uniform_iff
#print axioms exact_test
#print axioms first_clause
#print axioms eventually_uniform
#print axioms counterexample
end SeriesAllocation
