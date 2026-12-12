import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Product Lebesgue probability on the unit cube and moments of the sample mean. -/

namespace Fos
open MeasureTheory Finset ProbabilityTheory
noncomputable section

def cube (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => volume.restrict (Set.Icc (0 : ℝ) 1))

def average {n : ℕ} (y : Fin n → ℝ) : ℝ := (∑ i, y i) / n

private abbrev unitLaw : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

private theorem unit_probability : IsProbabilityMeasure unitLaw where
  measure_univ := by simp [unitLaw, Real.volume_Icc]

attribute [local instance] unit_probability

instance cube_probability (n : ℕ) : IsProbabilityMeasure (cube n) := by
  change IsProbabilityMeasure (Measure.pi (fun _ : Fin n => unitLaw))
  infer_instance

private theorem projection {n : ℕ} (i : Fin n) :
    MeasurePreserving (fun y : Fin n → ℝ => y i) (cube n) unitLaw :=
  measurePreserving_eval (fun _ : Fin n => unitLaw) i

private theorem unit_bounds : ∀ᵐ x ∂unitLaw, x ∈ Set.Icc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc

theorem cube_bounds (n : ℕ) : ∀ᵐ y ∂cube n, ∀ i, y i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ae_all_iff.mpr fun i => ?_
  exact (projection i).quasiMeasurePreserving.ae unit_bounds

private theorem distinct {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    ∀ᵐ y ∂cube n, y i ≠ y j := by
  have hi : iIndepFun (fun i (y : Fin n → ℝ) => y i) (cube n) :=
    iIndepFun_pi (μ := fun _ : Fin n => unitLaw)
      (X := fun _ => id) (fun _ => aemeasurable_id)
  have hmi : AEMeasurable (fun y => y i) (cube n) := (projection i).measurable.aemeasurable
  have hmj : AEMeasurable (fun y => y j) (cube n) := (projection j).measurable.aemeasurable
  have he := (hi.indepFun hij).map_prod_eq_prod_map_map hmi hmj
  rw [(projection i).map_eq, (projection j).map_eq] at he
  apply ae_of_ae_map (p := fun z : ℝ × ℝ => z.1 ≠ z.2) (hmi.prodMk hmj)
  rw [he]
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
  exact Filter.Eventually.of_forall fun x => (unitLaw.ae_ne x).mono fun _ h => h.symm

theorem cube_injective (n : ℕ) : ∀ᵐ y ∂cube n, Function.Injective y := by
  have h : ∀ᵐ y ∂cube n, ∀ i j, y i = y j → i = j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ _ => hij
    exact (distinct i j hij).mono fun _ h he => (h he).elim
  exact h.mono fun _ hy _ _ => hy _ _

private theorem unit_mem : MemLp (fun x : ℝ => x) 2 unitLaw :=
  memLp_of_bounded unit_bounds measurable_id.aestronglyMeasurable 2

private theorem coordinate_mean {n : ℕ} (i : Fin n) : (∫ y, y i ∂cube n) = 1/2 := by
  have h := integral_map (μ := cube n) (projection i).measurable.aemeasurable
    (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
  rw [← h, (projection i).map_eq]
  change (∫ x in Set.Icc (0 : ℝ) 1, x) = 1/2
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

theorem average_mean (n : ℕ) (hn : 0 < n) : (∫ y, average y ∂cube n) = 1/2 := by
  have hi (i : Fin n) (_ : i ∈ univ) : Integrable (fun y => y i) (cube n) :=
    (projection i).integrable_comp_of_integrable (unit_mem.integrable (by norm_num))
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold average
  rw [integral_div, integral_finsetSum univ hi]
  simp only [coordinate_mean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hp.ne']

theorem average_variance (n : ℕ) (hn : 0 < n) :
    (∫ y, (average y - 1/2)^2 ∂cube n) ≤ 1/(n:ℝ) := by
  have ha : AEMeasurable (@average n) (cube n) := by unfold average; fun_prop
  have he := variance_eq_integral ha
  rw [average_mean n hn] at he
  rw [← he]
  let S : (Fin n → ℝ) → ℝ := ∑ i : Fin n, fun y : Fin n → ℝ => y i
  have hs : variance S (cube n) = ∑ _i : Fin n, variance (fun x : ℝ => x) unitLaw :=
    variance_sum_pi (μ := fun _ : Fin n => unitLaw)
      (X := fun _ => fun x : ℝ => x) (fun _ => unit_mem)
  have hv : variance (fun x : ℝ => x) unitLaw ≤ 1 :=
    (variance_le_sq_of_bounded unit_bounds aemeasurable_id).trans (by norm_num)
  have hsum : variance S (cube n) ≤ (n : ℝ) := by
    rw [hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_of_le_one_right (by positivity) hv
  have hm : @average n = fun y => S y * (n : ℝ)⁻¹ := by
    funext y
    simp only [average, S, Finset.sum_apply, div_eq_mul_inv]
  rw [hm, variance_mul_const]
  refine (mul_le_mul_of_nonneg_right hsum (sq_nonneg _)).trans_eq ?_
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  field_simp


end
end Fos

#print axioms Fos.cube_bounds
#print axioms Fos.cube_injective
#print axioms Fos.average_mean
#print axioms Fos.average_variance
#print axioms Fos.cube
#print axioms Fos.average
#print axioms Fos.cube_probability
