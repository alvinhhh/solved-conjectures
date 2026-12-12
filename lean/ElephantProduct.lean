import ElephantDeterminacy
import ElephantLaws
import ElephantTransform
import Mathlib.Probability.Moments.Variance

open MeasureTheory ProbabilityTheory
noncomputable section
namespace ElephantMoment

lemma normalEven_pos (n : ℕ) : 0 < normalEven n := by
  unfold normalEven
  positivity

lemma xi_mean (Y : Measure ℝ) [IsProbabilityMeasure Y] (ρ : ℝ) :
    (∫ x, x ∂xiLaw Y ρ) = 0 := by
  simpa using xi_odd Y ρ 0

lemma product_odd (Y W : Measure ℝ) [IsProbabilityMeasure Y] [IsProbabilityMeasure W]
    (ρ : ℝ) (n : ℕ) :
    (∫ x, x^(2*n+1) ∂productLaw (xiLaw Y ρ) W) = 0 := by
  rw [product_moment, xi_odd, zero_mul]

namespace Inputs
variable {W Y : Measure ℝ} [IsProbabilityMeasure W] [IsProbabilityMeasure Y]
  {a ρ : ℝ} {D : ℝ → ℝ} (h : Inputs W Y a ρ D)
include h

lemma W_integrable (n : ℕ) : Integrable (fun w => w^n) W :=
  powers_integrable h.W_even_ne n

section Signed
omit [IsProbabilityMeasure W]

omit [IsProbabilityMeasure Y] in
lemma amplitude_memLp : MemLp (amplitude ρ) 2 Y := by
  apply (memLp_two_iff_integrable_sq (measurable_amplitude ρ).aestronglyMeasurable).mpr
  change Integrable (fun y => amplitude ρ y ^ (2*(1:ℕ))) Y
  simp only [amplitude_power]
  exact (h.finite 1).div_const _

lemma xi_mul_W (n : ℕ) :
    (∫ x, x^(2*n) ∂xiLaw Y ρ) * (∫ w, w^(2*n) ∂W) = normalEven n := by
  rw [xi_even, h.cancel_even]

lemma xi_integrable (n : ℕ) : Integrable (fun x => x^n) (xiLaw Y ρ) := by
  apply powers_integrable _ n
  intro k hk
  apply (normalEven_pos k).ne'
  rw [← h.xi_mul_W k, hk, zero_mul]

lemma xi_second : (∫ x, x^2 ∂xiLaw Y ρ) = 1 / (∫ w, w^2 ∂W) := by
  apply (eq_div_iff (show (∫ w, w^2 ∂W) ≠ 0 from h.W_even_ne 1)).mpr
  have he := h.xi_mul_W 1
  norm_num [normalEven, Nat.factorial] at he
  exact he

lemma W_second_pos : 0 < ∫ w, w^2 ∂W :=
  lt_of_le_of_ne (integral_nonneg fun w => sq_nonneg w) (h.W_even_ne 1).symm

theorem strict_moments :
    (∫ x, x ∂xiLaw Y ρ)^2 < ∫ x, x^2 ∂xiLaw Y ρ := by
  rw [xi_mean, zero_pow (by decide : (2:ℕ) ≠ 0), h.xi_second]
  exact one_div_pos.mpr h.W_second_pos

theorem xi_variance :
    MemLp id 2 (xiLaw Y ρ) ∧
    variance id (xiLaw Y ρ) = 1 / (∫ w, w^2 ∂W) ∧
    0 < variance id (xiLaw Y ρ) := by
  refine ⟨(memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr (h.xi_integrable 2), ?_⟩
  rw [variance_eq_integral aemeasurable_id]
  simp only [id_eq, xi_mean, sub_zero, h.xi_second]
  exact ⟨trivial, one_div_pos.mpr h.W_second_pos⟩

end Signed

theorem product_even (n : ℕ) :
    (∫ x, x^(2*n) ∂productLaw (xiLaw Y ρ) W) = normalEven n := by
  rw [product_moment, h.xi_mul_W]

lemma product_integrable (n : ℕ) :
    Integrable (fun x => x^n) (productLaw (xiLaw Y ρ) W) :=
  powers_integrable (fun k => by rw [h.product_even]; exact (normalEven_pos k).ne') n

theorem gaussian : productLaw (xiLaw Y ρ) W = gaussianReal 0 1 :=
  gaussian_of_moments h.product_integrable h.product_even (product_odd Y W ρ)

/-- Transfer to any probability space supporting the independent factors. -/
theorem hasLaw_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z : Ω → ℝ} (hx : HasLaw X (xiLaw Y ρ) P) (hz : HasLaw Z W P)
    (hind : IndepFun X Z P) :
    HasLaw (fun ω => X ω * Z ω) (gaussianReal 0 1) P := by
  have hm : HasLaw (fun p : ℝ × ℝ => p.1 * p.2) (gaussianReal 0 1)
      ((xiLaw Y ρ).prod W) := ⟨by fun_prop, h.gaussian⟩
  exact hm.comp (hind.hasLaw_prod hx hz)

/-- Concrete realization on ((ε,Y),W). The first pair is independent of W. -/
theorem realize :
    HasLaw (fun z : (ℝ × ℝ) × ℝ => z.1.1 * amplitude ρ z.1.2 * z.2)
      (gaussianReal 0 1) ((signLaw.prod Y).prod W) := by
  let f : ℝ × ℝ → ℝ := fun z => z.1 * amplitude ρ z.2
  have hf : Measurable f := measurable_fst.mul ((measurable_amplitude ρ).comp measurable_snd)
  have hpair : HasLaw Prod.fst (signLaw.prod Y) ((signLaw.prod Y).prod W) :=
    ⟨by fun_prop, by simp⟩
  have hw : HasLaw Prod.snd W ((signLaw.prod Y).prod W) :=
    ⟨by fun_prop, by simp⟩
  have hxi : HasLaw f (xiLaw Y ρ) (signLaw.prod Y) := ⟨hf.aemeasurable, rfl⟩
  exact h.hasLaw_mul (hxi.comp hpair) hw (indepFun_prod hf measurable_id)

end Inputs
end ElephantMoment
