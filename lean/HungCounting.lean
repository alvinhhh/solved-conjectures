import HungRank
import HungDistinct
import HungOne
import HungPair
import HungCells

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace HungSample
open MeasureTheory Finset
open scoped Classical

variable {k a : ℕ}

private theorem sum_constant_integral {Ω A : Type} [MeasurableSpace Ω] {m : Measure Ω}
    (S : Finset A) (F : A → Ω → ℝ) (b : ℝ)
    (hf : ∀ j ∈ S, Integrable (F j) m ∧ (∫ x, F j x ∂m) = b) :
    Integrable (fun x => ∑ j ∈ S, F j x) m ∧
      (∫ x, ∑ j ∈ S, F j x ∂m) = S.card * b := by
  have h := fun j hj => (hf j hj).1
  refine ⟨integrable_finsetSum S h, ?_⟩
  rw [integral_finsetSum S h, Finset.sum_congr (s₂ := S) (g := fun _ => b)
    rfl (fun j hj => (hf j hj).2), Finset.sum_const, nsmul_eq_mul]

private theorem rank_sample (ha : a ≤ k) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun x => f (rankVal x (a+1))) (sample unitLaw (k+1)) ∧
    (∫ x, f (rankVal x (a+1)) ∂sample unitLaw (k+1)) =
      (((k+1 : ℕ) : ℝ) * (choiceSet k a).card) *
        ∫ t in (0:ℝ)..1, f t * (t ^ a * (1-t)^(k-a)) := by
  let F := fun (j : Fin (k+1)) (s : Finset (Fin k)) =>
    (oneCell s j).indicator (fun z => f (z j))
  let b := ∫ t in (0:ℝ)..1, f t * (t ^ a * (1-t)^(k-a))
  have each (j : Fin (k+1)) (s : Finset (Fin k)) (hs : s ∈ choiceSet k a) :
      Integrable (F j s) (sample unitLaw (k+1)) ∧ (∫ x, F j s x ∂sample unitLaw (k+1)) = b := by
    have hcard := (Finset.mem_powersetCard.mp hs).2
    refine ⟨(cube_cont_integrable (hf.comp (continuous_apply j))).indicator (oneCell_meas s j), ?_⟩
    simpa only [F, b, hcard] using one_integral s j hf
  have H := sum_constant_integral (m := sample unitLaw (k+1)) Finset.univ
    (fun j x => ∑ s ∈ choiceSet k a, F j s x) ((choiceSet k a).card * b)
    (fun j _ => sum_constant_integral (choiceSet k a) (F j) b (each j))
  have he : (fun x => f (rankVal x (a+1))) =ᵐ[sample unitLaw (k+1)]
      fun x => ∑ j, ∑ s ∈ choiceSet k a, F j s x :=
    (distinct_sample _).mono fun x hx =>
      one_partition ha x hx f (fun j hc => rank_eq x j hx hc)
  refine ⟨H.1.congr he.symm, (integral_congr_ae he).trans (H.2.trans ?_)⟩
  rw [Finset.card_univ, Fintype.card_fin, mul_assoc]

private theorem adjacent_sample (ha : a ≤ k) {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    Integrable (fun x => f (rankVal x (a+1)) (rankVal x (a+2))) (sample unitLaw (k+2)) ∧
    (∫ x, f (rankVal x (a+1)) (rankVal x (a+2)) ∂sample unitLaw (k+2)) =
      (((k+2 : ℕ) : ℝ) * ((k+1 : ℕ) : ℝ) * (choiceSet k a).card) *
        ∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..t, f u t * (u ^ a * (1-t)^(k-a)) := by
  let F := fun (j : Fin (k+2)) (l : Fin (k+1)) (s : Finset (Fin k)) =>
    (pairCell s j l).indicator (fun z => f (z (j.succAbove l)) (z j))
  let b := ∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..t, f u t * (u ^ a * (1-t)^(k-a))
  have each (j : Fin (k+2)) (l : Fin (k+1)) (s : Finset (Fin k)) (hs : s ∈ choiceSet k a) :
      Integrable (F j l s) (sample unitLaw (k+2)) ∧
      (∫ x, F j l s x ∂sample unitLaw (k+2)) = b := by
    have hcard := (Finset.mem_powersetCard.mp hs).2
    have hc : Continuous (fun x : Fin (k+2) → ℝ => f (x (j.succAbove l)) (x j)) :=
      hf.comp (show Continuous (fun z : Fin (k+2) → ℝ => (z (j.succAbove l), z j)) from
        (continuous_apply _).prodMk (continuous_apply _))
    refine ⟨(cube_cont_integrable hc).indicator (pairCell_meas s j l), ?_⟩
    simpa only [F, b, hcard] using pair_integral s j l hf
  have H := sum_constant_integral (m := sample unitLaw (k+2)) Finset.univ
    (fun j x => ∑ l, ∑ s ∈ choiceSet k a, F j l s x)
    (((Finset.univ : Finset (Fin (k+1))).card : ℝ) * ((choiceSet k a).card * b))
    (fun j _ => sum_constant_integral Finset.univ
      (fun l x => ∑ s ∈ choiceSet k a, F j l s x) ((choiceSet k a).card * b)
      (fun l _ => sum_constant_integral (choiceSet k a) (F j l) b (each j l)))
  have he : (fun x => f (rankVal x (a+1)) (rankVal x (a+2))) =ᵐ[sample unitLaw (k+2)]
      fun x => ∑ j, ∑ l, ∑ s ∈ choiceSet k a, F j l s x :=
    (distinct_sample _).mono fun x hx =>
      pair_partition ha x hx f (fun j => rank_eq x j hx rfl)
        (fun b hb => unique_position (a := b) (Nat.le_of_lt_succ hb) x hx)
  refine ⟨H.1.congr he.symm, (integral_congr_ae he).trans (H.2.trans ?_)⟩
  simp only [Finset.card_univ, Fintype.card_fin, mul_assoc, b]

private theorem cancel_volume {C v : ℝ} (h : 1 = C * v) (w : ℝ) : C * w = w / v := by
  have hv : v ≠ 0 := by intro hv; rw [hv, mul_zero] at h; exact one_ne_zero h
  apply (eq_div_iff hv).2
  rw [mul_comm C w, mul_assoc, ← h, mul_one]

/-- The common number of choices of labels cancels by integrating 1. -/
theorem rank_normalized (ha : a ≤ k) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun x => f (rankVal x (a+1))) (sample unitLaw (k+1)) ∧
    (∫ x, f (rankVal x (a+1)) ∂sample unitLaw (k+1)) =
      (∫ t in (0:ℝ)..1, f t * (t ^ a * (1-t)^(k-a))) /
      (∫ t in (0:ℝ)..1, t ^ a * (1-t)^(k-a)) := by
  have h := (rank_sample ha (f := fun _ => 1) continuous_const).2
  simp only [integral_const, probReal_univ, one_smul, one_mul] at h
  exact ⟨(rank_sample ha hf).1, (rank_sample ha hf).2.trans (cancel_volume h _)⟩

theorem adjacent_normalized (ha : a ≤ k) {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    Integrable (fun x => f (rankVal x (a+1)) (rankVal x (a+2))) (sample unitLaw (k+2)) ∧
    (∫ x, f (rankVal x (a+1)) (rankVal x (a+2)) ∂sample unitLaw (k+2)) =
      (∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..t, f u t * (u ^ a * (1-t)^(k-a))) /
      (∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..t, u ^ a * (1-t)^(k-a)) := by
  have h := (adjacent_sample ha (f := fun _ _ => 1) continuous_const).2
  simp only [integral_const, probReal_univ, one_smul, one_mul] at h
  exact ⟨(adjacent_sample ha hf).1, (adjacent_sample ha hf).2.trans (cancel_volume h _)⟩

end HungSample
