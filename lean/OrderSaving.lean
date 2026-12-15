import OrderBudget

namespace OrderCover
open Finset
variable {α : Type*} [DecidableEq α]

/-- One graph of legal edges, with a vertex-simple path for each set
and each choice of its marked first letter. -/
def simpleCover (V : List α) (E : Finset (Edge α)) : Prop :=
  (∀ e ∈ E, legal V e) ∧
    ∀ U ⊆ V.toFinset, ∀ x ∈ U, simpleFrom V E U x

private theorem simple_legal (V v w : List α) (p : v.Perm V)
    (incl : ∀ x ∈ w, x ∈ V) (nd : (v :: post v w).Nodup) :
    ∀ e ∈ trace v w, legal V e := by
  induction w generalizing v with
  | nil => simp [trace]
  | cons x w ih =>
    rw [trace,show post v (x :: w) = move v x :: post (move v x) w from rfl] at *
    have xv := incl x (by simp)
    intro e he
    rcases mem_insert.mp he with rfl|he
    · refine ⟨p,xv,fun h => (List.nodup_cons.mp nd).1 ?_⟩
      have eq : move v x = v := by
        cases v with
        | nil => simp at h
        | cons a v => simp at h; subst a; simp [move]
      exact List.mem_cons.mpr (Or.inl eq.symm)
    exact ih _ ((List.perm_cons_erase (p.mem_iff.mpr xv)).symm.trans p)
      (fun a ha => incl a (List.mem_cons_of_mem _ ha)) (List.nodup_cons.mp nd).2 e he

open scoped Classical in
private theorem include_half {A B V : List α} {G E : Finset (Edge α)}
    (p : (A ++ B).Perm V) (inc : G ⊆ E)
    (cov : ∀ S ⊆ A.toFinset, ∀ x ∈ S, ∀ H : List α, H.Sublist B →
        simpleFrom (A ++ B) G (S ∪ H.toFinset) x)
    (U : Finset α) (sub : U ⊆ V.toFinset) (x : α) (hx : x ∈ U) (ha : x ∈ A) :
    simpleFrom V (E.filter (legal V)) U x := by
  classical
  let H := B.filter (· ∈ U)
  obtain ⟨v,w,pv,eq,nw,nd,ht⟩ := cov (U ∩ A.toFinset) inter_subset_right x
    (mem_inter.mpr ⟨hx,List.mem_toFinset.mpr ha⟩) H (List.filter_sublist ..)
  have same : (U ∩ A.toFinset) ∪ H.toFinset = U := by
    ext y
    have h (h : y ∈ U) := List.mem_append.mp (p.mem_iff.mpr (List.mem_toFinset.mp (sub h)))
    simp [H]
    grind
  rw [same] at eq
  have perm := pv.trans p
  have allin : ∀ a ∈ x :: w, a ∈ V := fun a h =>
    List.mem_toFinset.mp (sub (eq ▸ List.mem_toFinset.mpr h))
  refine ⟨v,w,perm,eq,nw,nd,?_⟩
  exact fun e h => mem_filter.mpr ⟨inc (ht h),simple_legal V v _ perm allin nd e h⟩

/-- The two halves are interchangeable. Every witness uses at most
one repeated move, and that move is of the first letter. -/
theorem paired_cover (A B : List α) (nd : (A ++ B).Nodup)
    (a : 2 ≤ A.length) (b : 2 ≤ B.length) :
    ∃ E, simpleCover (A ++ B) E ∧
      E.card ≤ halfBill A.length B.length + halfBill B.length A.length := by
  classical
  obtain ⟨G,g,c⟩ := orientation A B nd b
  obtain ⟨F,f,d⟩ := orientation B A (List.perm_append_comm.nodup_iff.mp nd) a
  refine ⟨(G ∪ F).filter (legal (A ++ B)),⟨fun _ h => (mem_filter.mp h).2,?_⟩,
    (card_filter_le ..).trans ((card_union_le G F).trans (Nat.add_le_add g f))⟩
  intro U sub x hx
  rcases List.mem_append.mp (List.mem_toFinset.mp (sub hx)) with ha|hb
  · exact include_half (List.Perm.refl _) subset_union_left c U sub x hx ha
  · exact include_half List.perm_append_comm subset_union_right d U sub x hx hb

/-- Open problem 5. The same vertex-simple construction beats the
level-seven inequality and every graph using distinct-label witnesses. -/
theorem saving_fourteen :
    ∃ E, simpleCover (List.range 14) E ∧ E.card ≤ 13116 ∧
      E.card < Nat.choose 14 7 * ((7+1)/2) ∧
      ∀ F, ordinaryCover (List.range 14).toFinset F → E.card < F.card := by
  let A := [0,1,2,3,4,5,6]
  let B := [7,8,9,10,11,12,13]
  have eq : A ++ B = List.range 14 := by decide
  obtain ⟨E,h,b⟩ := paired_cover A B (by rw [eq]; exact List.nodup_range) (by decide) (by decide)
  have cap : E.card ≤ 13116 := b.trans (by decide +kernel)
  have lt : E.card < Nat.choose 14 7 * ((7+1)/2) := lt_of_le_of_lt cap (by decide +kernel)
  rw [eq] at h
  refine ⟨E,h,cap,lt,?_⟩
  intro F cover
  have l := ordinary_lower _ _ 7 cover
  rw [List.toFinset_card_of_nodup List.nodup_range,List.length_range] at l
  exact lt.trans_le l

end OrderCover

#print axioms OrderCover.simpleCover
#print axioms OrderCover.paired_cover
#print axioms OrderCover.saving_fourteen
