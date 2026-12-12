import AETail
import AERetained
import AEAbs
import IVSlices

namespace AERound
open Finset SSI Inverse

variable {α : Type} [DecidableEq α]

private theorem mass_shape (U A : Finset α) :
    ∃ a b : ℕ, a + b = U.card ∧
      ∀ t : ℝ, mass U (fun _ => t) A = t^a * (1-t)^b := by
  induction U using Finset.induction_on with
  | empty => exact ⟨0,0, by simp, by simp [mass]⟩
  | @insert i U hi ih =>
    obtain ⟨a,b,hab,h⟩ := ih
    by_cases hm : i ∈ A
    · refine ⟨a+1,b,by rw [card_insert_of_notMem hi]; omega,fun t => ?_⟩
      rw [mass_insert _ hi, ite_eq_left hm, h, pow_succ]
      ring
    · refine ⟨a,b+1,by rw [card_insert_of_notMem hi]; omega,fun t => ?_⟩
      rw [mass_insert _ hi, ite_eq_right hm, h, pow_succ]
      ring
private theorem insert_mono {v : Game α} (hm : Monotone v) (i : α) :
    Monotone (fun S => v (insert i S)) :=
  fun _ _ h => hm (insert_subset_insert i h)

/-- Conditioning on any finite set of voters produces an increasing event curve. -/
private theorem biased_event {v : Game α} (hm : Monotone v) (hb : Binary v) (U : Finset α) :
    Event (curve U v) := by
  induction U using Finset.induction_on generalizing v with
  | empty =>
    have he : curve ∅ v = fun _ => v ∅ := by funext t; simp [curve, mass]
    rw [he]
    rcases hb ∅ with h | h
    · rw [h]
      exact Event.zero
    · rw [h]
      exact Event.one
  | @insert i U hi ih =>
    rw [show curve (insert i U) v = _ from funext (curve_insert hi v)]
    refine Event.split (ih hm hb) (ih (insert_mono hm i) (fun S => hb (insert i S))) ?_
    intro t ht
    refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hm (subset_insert i S)) ?_
    exact mass_nonneg (fun _ => t) (fun _ => ht) U S

variable [Fintype α]

/-- The discrepancy at each retained voter is controlled by the discarded power. -/
theorem individual (K : Finset α) (v : Game α) (hm : Monotone v) (hb : Binary v)
    (i : α) (hi : i ∈ K) :
    |phi (rounded K v) i - phi v i| ≤ factor K.card * tail K v := by
  apply (retained K v hi).trans
  rw [tail_eq, mul_sum]
  apply sum_le_sum
  intro A _
  have hma : Monotone (fun B => v (A ∪ B)) := fun _ _ h => hm (union_subset_union_right h)
  have he : Event (slice K v A) := biased_event hma (fun B => hb (A ∪ B)) Kᶜ
  obtain ⟨a,b,hab,hu⟩ := mass_shape (K.erase i) A
  have hcard : a + b + 1 = K.card := by rw [hab, card_erase_add_one hi]
  obtain ⟨c,d,_,hw⟩ := mass_shape K A
  have hwc : Continuous (fun t : ℝ => mass K (fun _ => t) A) := by
    simp_rw [hw]
    exact (continuous_id.pow _).mul ((continuous_const.sub continuous_id).pow _)
  have hl (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      t*(1-t)*(t^a*(1-t)^b) ≤ mass K (fun _ => t) A := by
    rw [← hu]
    have hh := mass_insert (fun _ => t) (notMem_erase i K) A
    rw [insert_erase hi] at hh
    rw [hh]
    apply mul_le_mul_of_nonneg_right _ (mass_nonneg _ (fun _ => ht) _ _)
    split <;> nlinarith [ht.1, ht.2]
  simp_rw [hu]
  exact round_abs he a b K.card (by omega) (by omega) _ hwc hl

end AERound

#print axioms AERound.individual
