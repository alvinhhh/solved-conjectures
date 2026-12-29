import HungSample

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace HungSample
open MeasureTheory Finset Set
open scoped Classical

private theorem sample_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ∀ᵐ x ∂sample unitLaw n, x i ≠ x j := by
  have hind : ProbabilityTheory.iIndepFun (fun i (x : Fin n → ℝ) => x i) (sample unitLaw n) :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n => unitLaw)
      (X := fun _ => id) (fun _ => aemeasurable_id)
  have heval := fun k : Fin n => (measurePreserving_eval (fun _ : Fin n => unitLaw) k).hasLaw
  have hpair := (hind.indepFun hij).hasLaw_prod (heval i) (heval j)
  refine ae_of_ae_map hpair.aemeasurable (p := fun z => z.1 ≠ z.2) ?_
  rw [hpair.map_eq]
  refine (Measure.ae_prod_iff_ae_ae (p := fun z : ℝ × ℝ => z.1 ≠ z.2)
    measurableSet_diagonal.compl).2 ?_
  have : NullSingletonClass unitLaw := by unfold unitLaw; infer_instance
  exact Filter.Eventually.of_forall fun x => (unitLaw.ae_ne x).mono fun _ h => h.symm

theorem distinct_sample (n : ℕ) : ∀ᵐ x ∂sample unitLaw n, Function.Injective x := by
  have h : ∀ᵐ x ∂sample unitLaw n, ∀ i j, i ≠ j → x i ≠ x j :=
    ae_all_iff.2 fun _ => ae_all_iff.2 fun _ => ae_all_iff.2 fun hij => sample_ne hij
  exact h.mono fun _ hx => Function.injective_iff_pairwise_ne.mpr fun i j hij => hx i j hij

theorem sample_support (n : ℕ) : ∀ᵐ x ∂sample unitLaw n, ∀ j, x j ∈ Set.Icc (0 : ℝ) 1 := by
  have h : ∀ᵐ t ∂unitLaw, t ∈ Icc (0 : ℝ) 1 :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun _ ht => Ioc_subset_Icc_self ht
  exact ae_all_iff.2 fun j =>
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => unitLaw) (i := j)).eventually h

theorem sample_map (n : ℕ) {Q : ℝ → ℝ} (hQ : Measurable Q) :
    Measure.map (fun x : Fin n → ℝ => fun j => Q (x j)) (sample unitLaw n) =
      sample (Measure.map Q unitLaw) n :=
  Measure.pi_map_pi (μ := fun _ : Fin n => unitLaw) (f := fun _ => Q)
    (fun _ => hQ.aemeasurable)

end HungSample
