import BranchLaw
import BranchTangent
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace BranchOrder

open Set Filter Real
open scoped Topology

open MeasureTheory

theorem test_integrable {μ : Measure ℝ} (hμ : UnitLaw μ) {p N : ℝ}
    (hp : 1 < p) (hN : 0 ≤ N) :
    Integrable (fun x => test p N (exp x)) μ := by
  have hi : Integrable exp μ := integrable_of_integral_eq_one hμ.mean
  apply ((hi.const_mul p).const_mul (N^(p-1))).mono'
    ((test_cont hp N).comp continuous_exp).aestronglyMeasurable
  filter_upwards with x
  obtain ⟨nn,b⟩ := test_bound hp hN (exp x)
  change ‖test p N (exp x)‖ ≤ _
  rw [Real.norm_of_nonneg nn]
  rw [abs_of_pos (exp_pos _)] at b
  exact b

/-- Convex order tested only on continuous convex functions with both
integrals finite still forces the full moment implication. -/
theorem cx_moment {μ ν : Measure ℝ} (hμ : UnitLaw μ) (hν : UnitLaw ν)
    (h : Cx μ ν) {p : ℝ} (hp : 1 < p) (hi : Moment ν p) : Moment μ p := by
  have equal : ∀ t : ℝ, (fun x => test p (exp t) (exp x)) =ᵐ[μ.restrict (Iic t)]
      (fun x => exp (p*x)) := by
    intro t
    filter_upwards [ae_restrict_mem (μ := μ) measurableSet_Iic] with x hx
    rw [test_agrees hp (exp_pos x).le (exp_le_exp.mpr hx),mul_comm p,Real.exp_mul]
  have cov : AECover μ atTop (fun t : ℝ => Iic t) := aecover_Iic tendsto_id
  refine cov.integrable_of_integral_bounded_of_nonneg_ae
    (∫ x, exp (p*x) ∂ν) ?_ (ae_of_all μ fun x => (exp_pos _).le) ?_
  · intro t
    exact (test_integrable hμ hp (exp_pos t).le).integrableOn.congr_fun_ae (equal t)
  refine Eventually.of_forall fun t => ?_
  have n := (exp_pos t).le
  have m := test_integrable hμ hp n
  have v := test_integrable hν hp n
  have nn : 0 ≤ᵐ[μ] (fun x => test p (exp t) (exp x)) :=
    ae_of_all μ fun x => (test_bound hp n (exp x)).1
  rw [← integral_congr_ae (equal t)]
  refine (setIntegral_le_integral m nn).trans
    ((h _ (test_convex hp n) (test_cont hp _) m v).trans (integral_mono v hi ?_))
  intro x
  change test p (exp t) (exp x) ≤ exp (p*x)
  rw [mul_comm p, Real.exp_mul]
  exact tangent_under hp (le_min (le_max_left _ _) n) (exp_pos x).le

end BranchOrder

#print axioms BranchOrder.test_integrable
#print axioms BranchOrder.cx_moment
