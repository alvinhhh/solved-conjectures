import SharedClean
import SharedStart

set_option autoImplicit false
set_option warningAsError true

namespace OrderCover
open Finset

/-- Keep the starting order and the moves explicit for the simplicity proof. -/
private theorem row_suffix_trace {α : Type} [DecidableEq α] (seed pre rest : List α)
    (U B T R : Finset α) (x : α) (hR : R ⊆ T) (hx : x ∈ U \ (B ∪ R)) :
    trace (finish seed rest.reverse) (pre.reverse ++ R.toList ++ [x]) ⊆
      row seed (pre ++ rest) U B T := by
  let v := finish seed rest.reverse
  have sub : trace v pre.reverse ⊆ trace seed (pre ++ rest).reverse := by
    rw [List.reverse_append, trace_append]
    exact subset_union_right
  have eq : finish seed (pre ++ rest).reverse = finish v pre.reverse := by
    simp [finish, v, List.reverse_append]
  rw [List.append_assoc, trace_append, trace_append, row, eq]
  apply union_subset_union sub
  refine Subset.trans (s₂ := branch (finish v pre.reverse) U B R) ?_
    (subset_biUnion_of_mem _ (mem_powerset.mpr hR))
  unfold branch
  apply union_subset_union Subset.rfl
  simp only [trace, insert_empty_eq]
  exact singleton_subset_iff.mpr (mem_image_of_mem _ hx)

private theorem seed_valid {d : ℕ} (p : List (A d)) (T : Finset (A d))
    (nd : p.Nodup) (hp : p.toFinset = univ \ T) : OrderOK (seedOrder p T.toList) := by
  have perm : (p ++ T.toList).Perm (seedOrder p T.toList) := by
    match p with
    | [] | [_] => exact List.Perm.refl _
    | a :: b :: l => exact List.Perm.swap b a (l ++ T.toList)
  constructor
  · apply perm.nodup
    refine nd.append (nodup_toList _) ?_
    intro y hy ht
    exact (mem_sdiff.mp (hp ▸ List.mem_toFinset.mpr hy : y ∈ univ \ T)).2 (mem_toList.mp ht)
  · rw [List.toFinset_eq_of_perm _ _ perm.symm, List.toFinset_append, hp, toList_toFinset]
    exact sdiff_union_of_subset (subset_univ T)

theorem witness {d : ℕ} (T : Finset (A d)) {n : ℕ} (p : Fin n → List (A d))
    (B : Fin n → Finset (A d)) (h3 : 3 ≤ (univ \ T).card)
    (hc : covers (univ \ T) univ p B)
    (ho : ∀ j, (p j).Nodup ∧ (p j).toFinset = univ \ T) :
    ∀ S : Finset (A d), S.Nonempty → ∀ x ∉ S,
      SimpleServes (cleanEdges (edges univ T univ p (fun j => seedOrder (p j) T.toList) B)) S x := by
  intro S hS x hx
  obtain ⟨j, hj, pre, rest, eq, nd, mem, bot⟩ :=
    hc (S \ T) (sdiff_subset_sdiff (subset_univ S) (Subset.rfl : T ⊆ T))
  obtain ⟨core_nd, core_set⟩ := ho j
  rw [eq] at core_nd core_set
  have len : 3 ≤ (pre ++ rest).length := by
    rwa [← List.toFinset_card_of_nodup core_nd, core_set]
  let R := S ∩ T
  have apart : ∀ y ∈ pre ++ rest, y ∉ R.toList := by
    intro y hy hr
    have yt := (mem_inter.mp (mem_toList.mp hr)).2
    exact (mem_sdiff.mp (core_set ▸ List.mem_toFinset.mpr hy : y ∈ univ \ T)).2 yt
  have split : pre.toFinset ∪ R = S := by
    rw [mem]
    ext a
    simp only [R, mem_union, mem_sdiff, mem_inter]
    tauto
  have labels : (pre ++ R.toList).toFinset = S := by
    rw [List.toFinset_append, toList_toFinset, split]
  have out : x ∉ pre ++ R.toList := fun h => hx (labels ▸ List.mem_toFinset.mpr h)
  have ne : pre ++ R.toList ≠ [] := by
    intro e
    exact hS.ne_empty (by rw [← labels, e]; rfl)
  have simple := simple_start pre rest T.toList R.toList x len
    (core_nd.append (nodup_toList _) apart) out ne
  refine ⟨finish (seedOrder (pre ++ rest) T.toList) rest.reverse,
    pre.reverse ++ R.toList, ?_, by simp only [List.toFinset_append, List.toFinset_reverse,
      toList_toFinset, split], ?_, simple⟩
  · exact (List.nodup_reverse.mpr nd).append (nodup_toList _)
      (fun _ h => apart _ (List.mem_append.mpr (.inl (List.mem_reverse.mp h))))
  refine clean_path (order_finish (seed_valid _ T core_nd core_set) rest.reverse) ?_ simple
  unfold edges
  refine Subset.trans ?_ (subset_biUnion_of_mem
    (fun i => row (seedOrder (p i) T.toList) (p i) univ (B i) T) hj)
  rw [eq]
  refine row_suffix_trace _ pre rest univ (B j) T R x inter_subset_right ?_
  exact mem_sdiff.mpr ⟨mem_univ x, fun h => hx
    (union_subset (bot.trans sdiff_subset) inter_subset_left h)⟩

end OrderCover
