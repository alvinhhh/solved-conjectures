import LinkedRooted

/-! Extending a marked path to the required number of unmarked vertices. -/
namespace LinkedStar
open Finset
variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
variable {X Y P : Finset α} {a x : α} {d : ℕ}

theorem Path.forget (p : Path (Step R Y) a P x) : Path R a P x := by
  induction p with
  | point => exact .point _
  | next _ hn e ih => exact ih.next hn e.1

theorem unmarked_le (hd : Disjoint X Y) (p : Path (Step R Y) a P x) (hx : x ∈ Y) :
    (P ∩ X).card ≤ (P ∩ Y).card := by
  have h := p.count_pred X Y (by
    intro _ _ _ _ _ _ _ _ hstep hv
    exact hstep.2.resolve_right (disjoint_left.mp hd hv))
  have hid : P.erase x ∩ Y = (P ∩ Y).erase x := by ext; simp
  have hmem := mem_inter.mpr ⟨p.finish,hx⟩
  have hp := card_pos.mpr (show (P ∩ Y).Nonempty from ⟨x,hmem⟩)
  rw [hid,card_erase_of_mem hmem] at h
  omega

variable [DecidableRel R]

/-- Continue within X, using its minimum degree and the absence of loops. -/
theorem extend_inside (hd : Disjoint X Y) (irr : ∀ u, ¬ R u u)
    (internal : ∀ u ∈ X, d ≤ (X.filter (R u)).card + 1)
    (p : Path R a P x) (hP : P ⊆ X ∪ Y) (hx : x ∈ X)
    (hle : (P ∩ X).card ≤ d) :
    ∃ Q u, Path R a Q u ∧ Q ⊆ X ∪ Y ∧ u ∈ X ∧
      (Q ∩ X).card = d ∧ Q ∩ Y = P ∩ Y := by
  suffices H : ∀ (j : ℕ) (S : Finset α) (v : α), Path R a S v → S ⊆ X ∪ Y → v ∈ X →
      (S ∩ X).card + j = d → ∃ Q u, Path R a Q u ∧ Q ⊆ X ∪ Y ∧ u ∈ X ∧
        (Q ∩ X).card = d ∧ Q ∩ Y = S ∩ Y from
    H (d - (P ∩ X).card) P x p hP hx (by omega)
  intro j
  induction j with
  | zero =>
    intro S v q hS hv hc
    exact ⟨S,v,q,hS,hv,by omega,rfl⟩
  | succ j ih =>
    intro S v q hS hv hc
    have hmem := mem_inter.mpr ⟨q.finish,hv⟩
    have hremove := card_erase_of_mem hmem
    have pos := card_pos.mpr (show (S ∩ X).Nonempty from ⟨v,hmem⟩)
    have hdeg := internal v hv
    obtain ⟨w,hw,hn⟩ := exists_mem_notMem_of_card_lt_card
      (show ((S ∩ X).erase v).card < (X.filter (R v)).card by omega)
    obtain ⟨hwX,hvw⟩ := mem_filter.mp hw
    have hne : w ≠ v := fun h => irr v (h ▸ hvw)
    have hnS : w ∉ S := fun h => hn (mem_erase.mpr ⟨hne,mem_inter.mpr ⟨h,hwX⟩⟩)
    have cnt : (insert w S ∩ X).card + j = d := by
      rw [insert_inter_of_mem hwX,card_insert_of_notMem
        (show w ∉ S ∩ X from fun h => hnS (mem_inter.mp h).1)]
      omega
    have step := ih (insert w S) w (q.next hnS hvw)
      (insert_subset (mem_union_left _ hwX) hS) hwX cnt
    rw [insert_inter_of_notMem (disjoint_left.mp hd hwX)] at step
    exact step

/-- Enter X from Y and then continue inside X. -/
theorem extend_from_marked (hd : Disjoint X Y) (irr : ∀ u, ¬ R u u)
    (cross : ∀ u ∈ Y, d ≤ (X.filter (R u)).card)
    (internal : ∀ u ∈ X, d ≤ (X.filter (R u)).card + 1)
    (p : Path R a P x) (hP : P ⊆ X ∪ Y) (hx : x ∈ Y)
    (hlt : (P ∩ X).card < d) :
    ∃ Q u, Path R a Q u ∧ Q ⊆ X ∪ Y ∧ u ∈ X ∧
      (Q ∩ X).card = d ∧ Q ∩ Y = P ∩ Y := by
  obtain ⟨w,hw,hn⟩ := fresh_vertex (filter_subset _ _) (hlt.trans_le (cross x hx))
  obtain ⟨hwX,hxw⟩ := mem_filter.mp hw
  have cnt : (insert w P ∩ X).card ≤ d := by
    rw [insert_inter_of_mem hwX,card_insert_of_notMem
      (show w ∉ P ∩ X from fun h => hn (mem_inter.mp h).1)]
    omega
  have step := extend_inside hd irr internal (p.next hn hxw)
    (insert_subset (mem_union_left _ hwX) hP) hwX cnt
  rw [insert_inter_of_notMem (disjoint_left.mp hd hwX)] at step
  exact step

#print axioms extend_from_marked
end LinkedStar
