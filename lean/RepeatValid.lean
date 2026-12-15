import RepeatCover

namespace OrderCover
open Finset
variable {α : Type*} [DecidableEq α]

/-- Targets are always computed by move-to-front. -/
def legal (v : List α) (e : Edge α) :=
  e.1.Perm v ∧ e.2 ∈ v ∧ e.1.head? ≠ some e.2

private theorem start_valid {x : α} {v : List α} (hx : x ∈ v) (nd : v.Nodup)
    (h : 2 ≤ v.length) : legal v (source v x,x) := by
  have p := List.perm_cons_erase hx
  have npe : x ∉ v.erase x := nd.not_mem_erase
  refine ⟨List.perm_append_comm.trans p.symm, hx, ?_⟩
  have len := p.length_eq
  change (v.erase x ++ [x]).head? ≠ some x
  generalize v.erase x = t at npe len ⊢
  cases t with
  | nil => simp at len; omega
  | cons a t =>
    have ne : a ≠ x := by intro e; subst a; simp at npe
    simp [ne]

private theorem after_valid {v u : List α} (p : u.Perm v) {w : List α}
    (nd : w.Nodup) (sub : ∀ y ∈ w, y ∈ v)
    (first : ∀ y t, w = y :: t → u.head? ≠ some y) :
    ∀ e ∈ trace u w, legal v e := by
  induction w generalizing u with
  | nil => simp [trace]
  | cons a w ih =>
    intro e he
    have av := sub a (by simp)
    rw [trace,mem_insert] at he
    rcases he with rfl | ht
    · exact ⟨p,av,first _ _ rfl⟩
    have pm : (move u a).Perm v := (List.perm_cons_erase (p.mem_iff.mpr av)).symm.trans p
    obtain ⟨nw,nd'⟩ := List.nodup_cons.mp nd
    refine ih pm nd' (fun y hy => sub y (by simp [hy])) ?_ e ht
    intro y t eq
    subst w
    have ay : a ≠ y := by intro e; subst a; simp at nw
    simp [move,ay]

def repeated (v : List α) (E : Finset (Edge α)) :=
  (∀ e ∈ E, legal v e) ∧
    ∀ U ⊆ v.toFinset, ∀ x ∈ U, ∃ u w : List α,
      (x :: w).toFinset = U ∧ w.Nodup ∧ w.length ≤ U.card ∧ trace u (x :: w) ⊆ E

/-- Every set and specified first label is covered by valid edges.
The rest of the word has no repeat and may contain the first label. -/
theorem repeated_valid (v : List α) (nd : v.Nodup) (h : 2 ≤ v.length) :
    ∃ E : Finset (Edge α), repeated v E ∧ E.card + 3 ≤ 3*2^v.length := by
  classical
  let E := network v v.reverse
  obtain ⟨cap,cov⟩ := repeated_cover nd v.reverse (List.nodup_reverse.mpr nd)
  rw [List.length_reverse] at cap
  refine ⟨E.filter (legal v), ⟨fun _ he => (mem_filter.mp he).2, ?_⟩,
    (Nat.add_le_add_right (card_filter_le E (legal v)) 3).trans cap⟩
  intro U sub x hx
  have xv : x ∈ v := List.mem_toFinset.mp (sub hx)
  obtain ⟨w,eq,len,dw,hw,ht⟩ := cov U (by simpa using sub) x hx
  refine ⟨source v x,w,eq,dw,len,?_⟩
  intro e he
  refine mem_filter.mpr ⟨ht he,?_⟩
  rw [trace,mem_insert] at he
  rcases he with rfl | hr
  · exact start_valid xv nd h
  rw [source_move nd] at hr
  refine after_valid (u := move v x) (List.perm_cons_erase xv).symm dw ?_ ?_ e hr
  · intro y hy
    apply List.mem_toFinset.mp
    exact sub (by rw [← eq]; simp [hy])
  intro y t ew
  subst w
  have ne : x ≠ y := by intro e; subst y; simp at hw
  simp [move,ne]

end OrderCover

#print axioms OrderCover.legal
#print axioms OrderCover.repeated
#print axioms OrderCover.repeated_valid
