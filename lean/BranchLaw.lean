import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace BranchOrder

open Set Filter Real
open scoped Topology

open MeasureTheory

/-- All measures here are laws of logarithms. Their exponentials take values
in the positive half-line. -/
structure UnitLaw (μ : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  mean : ∫ x, exp x ∂μ = 1

def Moment (μ : Measure ℝ) (p : ℝ) : Prop := Integrable (fun x => exp (p*x)) μ

/-- μ precedes ν in convex order after passing from log-coordinates to levels. -/
def Cx (μ ν : Measure ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ConvexOn ℝ univ φ → Continuous φ →
    Integrable (fun x => φ (exp x)) μ → Integrable (fun x => φ (exp x)) ν →
    (∫ x, φ (exp x) ∂μ) ≤ ∫ x, φ (exp x) ∂ν

/-- An independent positive multiplier of mean one takes μ to ν. -/
def Factor (μ ν : Measure ℝ) : Prop := ∃ κ, UnitLaw κ ∧ μ ∗ κ = ν

variable {μ ν : Measure ℝ}

theorem moment_conv [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (p : ℝ) :
    Moment (μ ∗ ν) p ↔ Moment μ p ∧ Moment ν p := by
  have hm : Measurable (fun z : ℝ × ℝ => z.1+z.2) := by fun_prop
  have hc : Continuous (fun x => exp (p*x)) := by fun_prop
  unfold Moment Measure.conv
  rw [integrable_map_measure hc.aestronglyMeasurable hm.aemeasurable]
  simp only [Function.comp_def, mul_add, exp_add]
  constructor
  · intro h
    obtain ⟨y,hy⟩ := h.prod_left_ae.exists
    obtain ⟨x,hx⟩ := h.prod_right_ae.exists
    exact ⟨(integrable_mul_const_iff (isUnit_iff_ne_zero.mpr (exp_pos (p*y)).ne')
      (fun t => exp (p*t))).mp hy,
      (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (exp_pos (p*x)).ne')
      (fun t => exp (p*t))).mp hx⟩
  · rintro ⟨hx,hy⟩
    exact hx.mul_prod hy

theorem unit_conv (hμ : UnitLaw μ) (hν : UnitLaw ν) : UnitLaw (μ ∗ ν) := by
  let _ := hμ.prob
  let _ := hν.prob
  refine ⟨inferInstance,?_⟩
  have hm : Measurable (fun z : ℝ × ℝ => z.1+z.2) := by fun_prop
  rw [Measure.conv, integral_map hm.aemeasurable continuous_exp.aestronglyMeasurable]
  simp only [exp_add]
  rw [integral_prod_mul exp exp, hμ.mean, hν.mean, one_mul]

theorem factor_cx (hμ : UnitLaw μ) (h : Factor μ ν) : Cx μ ν := by
  obtain ⟨κ,hκ,rfl⟩ := h
  let _ := hμ.prob
  let _ := hκ.prob
  intro φ hv hc h1 h2
  have hm : Measurable (fun z : ℝ × ℝ => z.1+z.2) := by fun_prop
  have hi : Integrable (fun z : ℝ × ℝ => φ (exp (z.1+z.2))) (μ.prod κ) :=
    h2.comp_aemeasurable hm.aemeasurable
  rw [Measure.conv, integral_map hm.aemeasurable h2.aestronglyMeasurable,
    integral_prod _ hi]
  apply integral_mono_ae h1 hi.integral_prod_left
  filter_upwards [hi.prod_right_ae] with x hx
  have hx' : Integrable (φ ∘ (fun y => exp x * exp y)) κ := by
    simpa only [Function.comp_def, exp_add] using hx
  have hm1 : Integrable exp κ := integrable_of_integral_eq_one hκ.mean
  have j := hv.map_integral_le hc.continuousOn isClosed_univ
    (ae_of_all κ (fun y => mem_univ (exp x * exp y))) (hm1.const_mul (exp x)) hx'
  rw [integral_const_mul,hκ.mean,mul_one] at j
  simpa only [exp_add] using j

theorem factor_chain {κ : Measure ℝ} (hμ : UnitLaw μ) (h₁ : Factor μ ν) (h₂ : Factor ν κ) :
    Factor μ κ := by
  obtain ⟨η,hη,rfl⟩ := h₁
  obtain ⟨ξ,hξ,rfl⟩ := h₂
  let _ := hμ.prob
  let _ := hη.prob
  let _ := hξ.prob
  exact ⟨η ∗ ξ,unit_conv hη hξ,(Measure.conv_assoc μ η ξ).symm⟩

end BranchOrder

#print axioms BranchOrder.UnitLaw
#print axioms BranchOrder.Moment
#print axioms BranchOrder.Cx
#print axioms BranchOrder.Factor
#print axioms BranchOrder.moment_conv
#print axioms BranchOrder.unit_conv
#print axioms BranchOrder.factor_cx
#print axioms BranchOrder.factor_chain
