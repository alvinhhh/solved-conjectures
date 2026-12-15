import RepeatTree

namespace OrderCover
open Finset
variable {α : Type*} [DecidableEq α]

private theorem extra_contains (v H L : List α) (x : α) :
    insert (source v x,x) (tree (move v x) L.reverse [x]) ⊆ extra v (H ++ x :: L) := by
  induction H with
  | nil =>
    rw [List.nil_append,extra]
    exact insert_subset_insert _ subset_union_left
  | cons a _ ih =>
    rw [List.cons_append,extra]
    exact ih.trans (subset_union_right.trans (subset_insert _ _))

/-- Lower selected labels then, only if there were any, the marker again. -/
def part (x : α) (A : List α) := if A = [] then [] else A ++ [x]

private theorem part_end (v A : List α) (x : α) :
    finish (move v x) (part x A) = finish v (A ++ [x]) := by
  by_cases eq : A = []
  · simp [eq,part,finish]
  simp only [part, ite_eq_right eq, finish,List.foldl_append,List.foldl_cons,List.foldl_nil]
  exact reset v A x

private theorem part_trace (v L A : List α) (x : α) (ha : A.Sublist L) :
    trace (move v x) (part x A) ⊆ tree (move v x) L [x] := by
  by_cases eq : A = []
  · simp [part,eq,trace]
  rw [part,ite_eq_right eq]
  exact trace_tree _ _ ha

/-- For arbitrary choices on the two sides of x, the whole walk is
contained in the same network. Only the lower choices pay for a reset. -/
theorem repeated_walk {v : List α} (nd : v.Nodup) (x : α)
    {A H L U : List α} (a : A.Sublist L.reverse) (b : U.Sublist H.reverse) :
    trace (source v x) (x :: (part x A ++ U)) ⊆ network v (H ++ x :: L) := by
  have inc := extra_contains v H L x
  have enough : (A ++ [x] ++ U).Sublist (H ++ x :: L).reverse := by
    rw [List.reverse_append,List.reverse_cons]
    exact (a.append (List.Sublist.refl [x])).append b
  have high := trace_tree v [] enough
  rw [List.append_nil,trace_append] at high
  rw [trace,source_move nd, trace_append,part_end]
  apply insert_subset
  · exact mem_union_right _ (inc (mem_insert_self _ _))
  apply union_subset
  · exact (part_trace v L.reverse A x a).trans
      ((subset_insert _ _).trans (inc.trans subset_union_right))
  exact subset_union_right.trans (high.trans subset_union_left)

/-- Balanced splits are unnecessary: filter on either side of the
marked label in any fixed total ordering. -/
theorem repeated_cover {v : List α} (nd : v.Nodup)
    (desc : List α) (hd : desc.Nodup) :
    (network v desc).card + 3 ≤ 3*2^desc.length ∧
    ∀ U ⊆ desc.toFinset, ∀ x ∈ U, ∃ w : List α,
      (x :: w).toFinset = U ∧ w.length ≤ U.card ∧ w.Nodup ∧ w.head? ≠ some x ∧
      trace (source v x) (x :: w) ⊆ network v desc := by
  refine ⟨network_size _ _,?_⟩
  intro S sub x hx
  obtain ⟨H,L,e⟩ := List.append_of_mem (List.mem_toFinset.mp (sub hx))
  subst desc
  let A := L.reverse.filter (· ∈ S)
  let B := H.reverse.filter (· ∈ S)
  have valid : (part x A ++ B).Nodup ∧ (part x A ++ B).head? ≠ some x := by
    have al : A.Sublist L.reverse := List.filter_sublist ..
    have bh : B.Sublist H.reverse := List.filter_sublist ..
    have base : (A ++ x :: B).Sublist (H ++ x :: L).reverse := by
      rw [List.reverse_append,List.reverse_cons]
      simpa using (al.append (List.Sublist.refl [x])).append bh
    have aux : ∀ (a b : List α), (a ++ x :: b).Nodup →
        (part x a ++ b).Nodup ∧ (part x a ++ b).head? ≠ some x := by
      intro a b ds
      cases a with
      | nil =>
        obtain ⟨nx,db⟩ := List.nodup_cons.mp ds
        refine ⟨by simpa [part] using db,?_⟩
        cases b with
        | nil => simp [part]
        | cons y ys =>
          have ne : y ≠ x := by intro e; subst y; simp at nx
          simp [part,ne]
      | cons y ys =>
        have nx := (List.nodup_cons.mp ds).1
        have ne : y ≠ x := by intro e; subst y; simp at nx
        exact ⟨by simpa [part] using ds,by simp [part,ne]⟩
    exact aux _ _ ((List.nodup_reverse.mpr hd).sublist base)
  refine ⟨part x A ++ B,?_,?_,valid.1,valid.2,repeated_walk nd x (List.filter_sublist ..) (List.filter_sublist ..)⟩
  · apply Finset.ext
    intro y
    have suby : y ∈ S → y ∈ (H ++ x :: L).toFinset := fun hy => sub hy
    simp only [List.mem_toFinset,List.mem_append,List.mem_cons] at suby
    by_cases emp : A = []
    · have no : y ∈ L → y ∉ S := by
        intro yl ys
        have h : y ∈ A := by simp [A,yl,ys]
        simp [emp] at h
      simp [part,emp,B]
      grind
    simp only [part,ite_eq_right emp,List.mem_toFinset,List.mem_cons,List.mem_append,A,B,
      List.mem_filter,List.mem_reverse,decide_eq_true_eq,List.not_mem_nil,or_false]
    grind
  · have base : (A ++ [x] ++ B).Sublist (H ++ x :: L).reverse := by
      rw [List.reverse_append,List.reverse_cons]
      have al : A.Sublist L.reverse := List.filter_sublist ..
      have bh : B.Sublist H.reverse := List.filter_sublist ..
      exact (al.append (List.Sublist.refl [x])).append bh
    have ds := (List.nodup_reverse.mpr hd).sublist base
    have inside : (A ++ [x] ++ B).toFinset ⊆ S := by
      intro y hy
      simp [A,B] at hy
      grind
    have bound := card_le_card inside
    rw [List.toFinset_card_of_nodup ds] at bound
    by_cases emp : A = []
    · simp [emp,part] at bound ⊢
      omega
    rwa [part,ite_eq_right emp]

end OrderCover

#print axioms OrderCover.part
#print axioms OrderCover.repeated_walk
#print axioms OrderCover.repeated_cover
