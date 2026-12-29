import HungSample

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace HungSample
open MeasureTheory Finset Set
open scoped Classical

variable {k : ℕ} (j : Fin (k+1)) (g : ℝ → (Fin k → ℝ) → ℝ)
  (hg : Integrable (fun x : Fin (k+1) → ℝ => g (x j) (fun a => x (j.succAbove a)))
    (sample unitLaw (k+1)))

include hg

private theorem split_unit_integrable :
    Integrable (Function.uncurry g) (unitLaw.prod (sample unitLaw k)) := by
  have hp := measurePreserving_piFinSuccAbove (α := fun _ => ℝ) (fun _ => unitLaw) j
  exact (hp.integrable_comp_emb
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).measurableEmbedding
    (g := Function.uncurry g)).mp hg

theorem split_unit_fiber_ae :
    ∀ᵐ t ∂unitLaw, Integrable (g t) (sample unitLaw k) :=
  (split_unit_integrable j g hg).prod_right_ae

theorem split_unit_restrict :
    (∫ x, g (x j) (fun a => x (j.succAbove a)) ∂sample unitLaw (k+1)) =
      ∫ t, (∫ y, g t y ∂sample unitLaw k) ∂unitLaw := by
  have hp := measurePreserving_piFinSuccAbove (α := fun _ => ℝ) (fun _ => unitLaw) j
  exact (hp.integral_comp' (Function.uncurry g)).trans
    (integral_prod _ (split_unit_integrable j g hg))

theorem split_unit :
    (∫ x, g (x j) (fun a => x (j.succAbove a)) ∂sample unitLaw (k+1)) =
      ∫ t in (0 : ℝ)..1, ∫ y, g t y ∂sample unitLaw k := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact split_unit_restrict j g hg

end HungSample
