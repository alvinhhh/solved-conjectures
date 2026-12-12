import CaptureEvents
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Find

/-! Each deletion rule has a response for a nonempty population and a
pool of k + 1 sites. No metric assumptions are needed. -/
noncomputable section
namespace CaptureEvents
open Finset ThreeCenters

variable {I X : Type*} [DecidableEq I] [DecidableEq X]
  {T O : Finset X} {W : Finset I} {k q : ℕ}

omit [DecidableEq I] in
theorem light_site (size : T.card = k+1) (live : W.Nonempty)
    (f : I → X) (hf : ∀ i ∈ W, f i ∈ T) :
    ∃ a ∈ T, k * (W.filter fun i => f i = a).card < W.card := by
  by_contra! h
  have sum : ∑ a ∈ T, k * (W.filter fun i => f i = a).card = k * W.card := by
    rw [← mul_sum, sum_card_fiberwise_eq_card_filter, filter_true_of_mem hf]
  have bound : (∑ _a ∈ T, W.card) ≤ k * W.card := sum ▸ sum_le_sum h
  rw [sum_const,smul_eq_mul,size,Nat.add_mul,one_mul] at bound
  have := card_pos.mpr live
  omega

omit [DecidableEq I] in
theorem assignment_exists (d : I → X → ℕ) (size : T.card = k+1) (live : W.Nonempty) :
    ∃ D, D.card = k ∧ D ⊆ T ∧
      ∃ f : I → X, (∀ i ∈ W, f i ∈ T ∧ ∀ z ∈ T, d i (f i) ≤ d i z) ∧
        ∀ a ∈ T, a ∉ D → k * (W.filter fun i => f i = a).card < W.card := by
  have non : T.Nonempty := card_pos.mp (by omega)
  choose f hf near using fun i : I => T.exists_min_image (d i) non
  obtain ⟨a,ha,drop⟩ := light_site size live f (fun i _ => hf i)
  refine ⟨T.erase a,by rw [card_erase_of_mem ha,size]; omega,erase_subset _ _,f,
    fun i _ => ⟨hf i,near i⟩,?_⟩
  intro b hb miss
  have eq : b = a := by_contra fun ne => miss (mem_erase.mpr ⟨ne,hb⟩)
  exact eq.symm ▸ drop

omit [DecidableEq I] in
theorem earliest (d : I → X → ℕ) (g : Bool) (hq : 0 < q) (enough : q ≤ W.card)
    (more : O.card < T.card) :
    ∃ a r, eligible d q g T O W a r ∧
      ∀ b t, eligible d q g T O W b t → r ≤ t := by
  classical
  have h : ∃ r, ∃ a, eligible d q g T O W a r := by
    obtain ⟨a,ha,hn⟩ := exists_mem_notMem_of_card_lt_card more
    obtain ⟨i,_,maximal⟩ := W.exists_max_image (fun j => d j a) (card_pos.mp (hq.trans_le enough))
    refine ⟨d i a,a,ha,?_⟩
    simpa only [hn,ite_false,captureBall,filter_true_of_mem maximal] using enough
  obtain ⟨a,ha⟩ := Nat.find_spec h
  exact ⟨a,_,ha,fun b _ hb => Nat.find_min' h ⟨b,hb⟩⟩

theorem sweep_possible (d : I → X → ℕ) (g : Bool) (size : T.card = k+1)
    (hq : 0 < q) (sub : O ⊆ T) (room : W.card + O.card*q ≤ k*q) :
    ∃ D, D.card = k ∧ D ⊆ T ∧ Sweep d q g T D O W := by
  induction W using Finset.strongInductionOn generalizing O with
  | _ U ih =>
    have le : O.card ≤ k := Nat.le_of_mul_le_mul_right (by omega) hq
    by_cases small : U.card < q
    · obtain ⟨D,hD,hT,hd⟩ := exists_subsuperset_card_eq sub le (by omega)
      exact ⟨D,hd,hT,.done small hD⟩
    obtain ⟨a,r,now,first⟩ := earliest (O:=O) (T:=T) d g hq (le_of_not_gt small) (by omega)
    let B := captureBall d U a r
    have split : (U \ B).card + B.card = U.card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    have inc : (U \ B).card + (insert a O).card*q ≤ k*q ∧ 0 < B.card := by
      by_cases ha : a ∈ O
      · rw [insert_eq_of_mem ha]
        have hit : B.Nonempty := ((ite_eq_left ha).mp now.2).2
        exact ⟨by omega,card_pos.mpr hit⟩
      · rw [card_insert_of_notMem ha,Nat.add_mul,one_mul]
        have new : q ≤ B.card := (ite_eq_right ha).mp now.2
        omega
    have strict : U \ B ⊂ U := ssubset_iff_of_subset sdiff_subset |>.mpr (by
      obtain ⟨i,hi⟩ := card_pos.mp inc.2
      exact ⟨i,(mem_filter.mp hi).1,fun h => (mem_sdiff.mp h).2 hi⟩)
    obtain ⟨D,hd,hT,tail⟩ := ih _ strict (insert_subset now.1 sub) inc.1
    exact ⟨D,hd,hT,.event now first tail⟩

theorem sweep_exists (d : I → X → ℕ) (g : Bool) (size : T.card = k+1) (hk : 0 < k)
    (live : W.Nonempty) :
    ∃ D, D.card = k ∧ D ⊆ T ∧ Sweep d (threshold W.card k) g T D ∅ W := by
  apply sweep_possible d g size
  · exact (short_iff hk).2 (by simpa using card_pos.mpr live)
  · exact empty_subset _
  · rw [card_empty,zero_mul,add_zero]
    exact le_of_not_gt (fun h => (lt_irrefl _) ((short_iff hk).2 h))

end CaptureEvents

#print axioms CaptureEvents.light_site
#print axioms CaptureEvents.assignment_exists
#print axioms CaptureEvents.earliest
#print axioms CaptureEvents.sweep_possible
#print axioms CaptureEvents.sweep_exists
