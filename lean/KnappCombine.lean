import KnappLocal

/-! The coefficient of the convolution minus the original at the critical rank. -/
open Finset
open scoped Classical
noncomputable section
namespace Knapp
variable {α : Type*} [DecidableEq α]

theorem sum_split_pairs {E S N : Finset α} (he : S ∪ N = E) (hd : Disjoint S N)
    (f : Finset α → Finset α → ℤ) :
    (∑ A ∈ E.powerset, ∑ V ∈ (E \ A).powerset, f A V) =
    ∑ U ∈ S.powerset, ∑ W ∈ U.powerset, ∑ I ∈ N.powerset,
      ∑ J ∈ (N \ I).powerset, f (W ∪ I) ((U \ W) ∪ J) := by
  calc
    _ = ∑ W ∈ S.powerset, ∑ I ∈ N.powerset, ∑ C ∈ (S \ W).powerset,
        ∑ J ∈ (N \ I).powerset, f (W ∪ I) (C ∪ J) := by
      rw [← he, sum_disjoint_union hd]
      refine sum_congr rfl fun W hw => sum_congr rfl fun I hi => ?_
      have hw' := mem_powerset.mp hw
      have hi' := mem_powerset.mp hi
      have hdiff : (S ∪ N) \ (W ∪ I) = (S \ W) ∪ (N \ I) := by
        ext x
        simp only [mem_union, mem_sdiff]
        have h1 : x ∈ W → x ∈ S := fun h => hw' h
        have h2 : x ∈ I → x ∈ N := fun h => hi' h
        have h3 : x ∈ S → x ∈ N → False := fun hs hn => disjoint_left.mp hd hs hn
        tauto
      rw [hdiff]
      exact sum_disjoint_union (Disjoint.mono sdiff_subset sdiff_subset hd) (f (W ∪ I))
    _ = ∑ W ∈ S.powerset, ∑ C ∈ (S \ W).powerset, ∑ I ∈ N.powerset,
        ∑ J ∈ (N \ I).powerset, f (W ∪ I) (C ∪ J) := by
      exact sum_congr rfl fun W _ => Finset.sum_comm
    _ = _ := sum_pairs S (fun W C => ∑ I ∈ N.powerset,
        ∑ J ∈ (N \ I).powerset, f (W ∪ I) (C ∪ J))

namespace Critical
variable {G : IntervalGreedoid α} {E S N : Finset α}
  {b : Finset α → Finset α} {k : ℕ} (h : Critical G E S N b k)
include h

/-- Summing over the inaccessible singletons leaves a power of two, except when
the initial part W already has rank k. -/
lemma sum_rest {U W : Finset α} (hu : U ⊆ S) (hw : W ⊆ U) :
    (∑ I ∈ N.powerset, ∑ J ∈ (N \ I).powerset,
      rowTerm G E b k (W ∪ I) ((U \ W) ∪ J)) =
    if rank G U = k then
      ((-1 : ℤ) ^ (U \ W).card * alt G k W) *
        (if rank G W = k then 1 else (2 : ℤ) ^ (unlocked G N U).card)
    else 0 := by
  have hq : unlocked G N U ⊆ N := filter_subset _ _
  by_cases hr : rank G U = k
  · rw [ite_eq_left hr, ← unlock_count hq (rank G W = k), Finset.mul_sum]
    refine sum_congr rfl fun I hi => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun J hj => ?_
    rw [h.row_formula hu hw (mem_powerset.mp hi) (mem_powerset.mp hj)]
    simp only [hr, true_and, mul_ite, mul_zero]
  · rw [ite_eq_right hr]
    refine Finset.sum_eq_zero fun I hi => Finset.sum_eq_zero fun J hj => ?_
    rw [h.row_formula hu hw (mem_powerset.mp hi) (mem_powerset.mp hj)]
    exact ite_eq_right (fun h' => hr h'.1)

lemma sum_row {U : Finset α} (hu : U ⊆ S) :
    (∑ W ∈ U.powerset, ∑ I ∈ N.powerset, ∑ J ∈ (N \ I).powerset,
      rowTerm G E b k (W ∪ I) ((U \ W) ∪ J)) =
    (if G.feasible U ∧ U.card = k then (1 : ℤ) else 0) +
      (if rank G U = k then delta G N U *
        ((if G.feasible U then 1 else 0) - fullWeight G k U) else 0) := by
  by_cases hr : rank G U = k
  · rw [ite_eq_left hr]
    have hc : (G.feasible U ∧ U.card = k) ↔ G.feasible U :=
      ⟨And.left, fun hf => ⟨hf,(rank_eq_card G hf).symm.trans hr⟩⟩
    simp only [hc]
    calc
      _ = (delta G N U + 1) *
          (∑ W ∈ U.powerset, (-1 : ℤ) ^ (U \ W).card * alt G k W) -
          delta G N U * fullWeight G k U := by
        unfold fullWeight
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine sum_congr rfl fun W hw => ?_
        rw [h.sum_rest hu (mem_powerset.mp hw), ite_eq_left hr]
        by_cases hW : rank G W = k
        · rw [ite_eq_left hW, ite_eq_left hW]
          ring
        · rw [ite_eq_right hW, ite_eq_right hW]
          unfold delta
          ring
      _ = _ := by rw [alt_invert G U hr]; ring
  · have hn : ¬(G.feasible U ∧ U.card = k) :=
      fun h' => hr ((rank_eq_card G h'.1).trans h'.2)
    rw [ite_eq_right hn, ite_eq_right hr, zero_add]
    refine Finset.sum_eq_zero fun W hw => ?_
    rw [h.sum_rest hu (mem_powerset.mp hw), ite_eq_right hr]

theorem coefficient_defect :
    convAt G E b k = countAt G E k + defect G S N k := by
  have hc : countAt G E k = countAt G S k := by
    symm
    apply Finset.sum_subset (powerset_mono.mpr h.sub)
    intro D hd hn
    exact ite_eq_right fun ht => hn (mem_powerset.mpr
      (h.small ht.1 (mem_powerset.mp hd) ht.2.le))
  rw [hc]
  unfold convAt countAt defect
  rw [sum_split_pairs h.whole h.dis (rowTerm G E b k), ← Finset.sum_add_distrib]
  exact sum_congr rfl fun U hu => h.sum_row (mem_powerset.mp hu)

theorem defect_zero (he : CoefficientsAgree G E b) : defect G S N k = 0 := by
  have hh := he k h.lt.le
  rw [h.coefficient_defect] at hh
  omega

end Critical

#print axioms Critical.coefficient_defect
#print axioms Critical.defect_zero
end Knapp
