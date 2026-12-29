import SignatureModel
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory

namespace LifeSignature

theorem iid_injective (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∀ᵐ x ∂(Measure.pi (fun _ : Idx => μ)), Function.Injective x := by
  suffices h : ∀ᵐ x ∂(Measure.pi (fun _ : Idx => μ)), ∀ i j : Idx, x i = x j → i = j from
    h.mono fun _ hx _ _ => hx _ _
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  by_cases hij : i = j
  · exact ae_of_all _ fun _ _ => hij
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij
  -- Split off coordinate j. For each fixed value the other coordinate avoids it a.s.
  have hpair : ∀ᵐ z ∂(μ.prod (Measure.pi (fun _ : Fin 5 => μ))), z.2 l ≠ z.1 := by
    refine (Measure.ae_prod_iff_ae_ae ?_).2
      (ae_of_all _ fun a => Measure.ae_eval_ne (fun _ : Fin 5 => μ) l a)
    change MeasurableSet {z : ℝ × (Fin 5 → ℝ) | z.2 l = z.1}ᶜ
    have hcoord : Measurable (fun z : ℝ × (Fin 5 → ℝ) => z.2 l) :=
      (measurable_pi_apply (X := fun _ : Fin 5 => ℝ) l).comp measurable_snd
    exact (measurableSet_eq_fun hcoord measurable_fst).compl
  have hs := measurePreserving_piFinSuccAbove (n := 5) (fun _ => μ) j
  exact (hs.quasiMeasurePreserving.ae hpair).mono fun _ h he => (h he).elim

theorem iid_permute (μ : Measure ℝ) [IsProbabilityMeasure μ] (e : Equiv.Perm Idx) :
    MeasurePreserving (fun x : Life => x ∘ e)
      (Measure.pi (fun _ : Idx => μ)) (Measure.pi (fun _ : Idx => μ)) :=
  measurePreserving_arrowCongr' (fun _ => μ) (fun _ => μ) e.symm
    (MeasurableEquiv.refl ℝ) (fun _ => MeasurePreserving.id μ)

theorem event_measurable (k : ℕ) (m : Mask) : MeasurableSet (event k m) := by
  have hr : Measurable (fun x : Life => remaining x k) := by
    refine measurable_pi_iff.2 fun i => ?_
    have hc : Measurable (fun x : Life => fun j : Idx => decide (x j < x i)) := by
      refine measurable_pi_iff.2 fun j => measurable_to_bool ?_
      change MeasurableSet {x : Life | decide (x j < x i) = true}
      simp only [decide_eq_true_eq]
      exact measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
    have hsize (x : Life) : size (fun j => decide (x j < x i)) = rankOf x i := by
      unfold size rankOf
      apply congrArg Finset.card
      ext j
      simp only [Finset.mem_filter, decide_eq_true_eq]
    simpa only [Function.comp_def, hsize, remaining] using
      (measurable_of_finite (fun b : Mask => decide (k ≤ size b))).comp hc
  exact hr (measurableSet_singleton m)

end LifeSignature
