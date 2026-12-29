import TightDetour

/-! The index-three description remains valid when only the host is
connected. A common visible direction or complementary direction sets
suffice for the propagation of the bipartition. -/

namespace TightCayley.Pattern

variable {V D H : Type} {P : Pattern V D} [AddCommGroup H] {k : ℕ}

open scoped Classical

theorem directions_opposite [Fintype D] (hr : P.Regular k) (hd : Fintype.card D = 2*k)
    {x y : V} (gap : ¬∃ u, P.Used x u ∧ P.Used y u) (s : D) :
    P.Used y s ↔ ¬P.Used x s := by
  have h : P.directions x ∩ P.directions y = ∅ := by
    ext i
    simp only [Finset.mem_inter,mem_directions,Finset.notMem_empty,iff_false]
    exact fun e => gap ⟨i,e⟩
  have he := Finset.card_union_add_card_inter (P.directions x) (P.directions y)
  rw [h, Finset.card_empty, add_zero, hr x, hr y] at he
  have hall := Finset.eq_of_subset_of_card_le
    (Finset.subset_univ (P.directions x ∪ P.directions y))
    (show (Finset.univ : Finset D).card ≤ (P.directions x ∪ P.directions y).card from
      by rw [Finset.card_univ,hd,he,two_mul])
  have hor : P.Used x s ∨ P.Used y s := by
    have m : s ∈ P.directions x ∪ P.directions y := by rw [hall]; exact Finset.mem_univ _
    simpa only [Finset.mem_union,mem_directions] using m
  exact ⟨fun hy hx => gap ⟨s,hx,hy⟩,hor.resolve_left⟩

namespace Layout

variable (E : P.Layout H)

theorem global_sides [Fintype D] (hr : P.Regular k) (hd : Fintype.card D = 2*k)
    (hw : E.Boundary) {b z : V} {a : D} (he : P.arc b a z)
    (hs : Spans (fun s w => w + E.dir s) (E.pos b)) :
    ∃ B : P.Sides, B.left b ∧ B.pos a := by
  have hb : P.Used b a := ⟨z,he⟩
  let C (x : V) := ∀ s, P.Used x s ↔ (P.Used x a ↔ P.Used b s)
  have turn {x y : V} (h : ∀ s, P.Used y s ↔ ¬P.Used x s) (hx : C x) : C y := by
    intro s
    rw [h s,h a,hx s]
    by_cases t : P.Used x a <;> simp [t]
  have edge {x s y} (hx : C x) (h : P.arc x s y) : C y :=
    turn (E.flip_used hw hr hd h) hx
  have all : ∀ x, C x := by
    refine E.lift_passage hs hw C (by intro s; simp only [hb,true_iff]) edge ?_
    intro w hole x y s t hx hy h
    by_cases hi : ∃ u, P.Used x u ∧ P.Used y u
    · obtain ⟨u,ax,ay⟩ := hi
      obtain ⟨r,v,c,e,f,g,i⟩ := E.detour hw hole hx hy ax ay
      exact edge (edge (edge (edge h e) f) g) i
    · exact turn (directions_opposite hr hd hi) h
  have opp : ∀ s, P.Used b (P.rev s) ↔ ¬P.Used b s := by
    intro s
    constructor
    · rintro h ⟨y,hy⟩
      exact (E.flip_used hw hr hd hy _).mp ⟨b,P.reverse hy⟩ h
    · intro h
      obtain ⟨v,hv⟩ := E.missing_disjoint hw he s h
      have t : P.Used v (P.rev s) := ⟨z,P.reverse hv⟩
      rw [E.flip_used hw hr hd hv _,E.flip_used hw hr hd he _] at t
      exact not_not.mp t
  exact ⟨⟨fun x => P.Used x a,P.Used b,opp,all⟩,hb,hb⟩

theorem shade_character (B : P.Sides) (hw : E.Boundary) (i : B.I)
    (hs : Spans (fun s w => w + E.dir s) 0) :
    ∃ (χ : H →+ Fin 3), Function.Surjective χ ∧ ∀ w, E.shade B w = χ w + E.shade B 0 := by
  have h (x : H) : ∀ y, E.shade B (x + y) - E.shade B y = E.shade B x - E.shade B 0 := by
    refine hs (fun y => E.shade B (x+y) - E.shade B y = E.shade B x - E.shade B 0)
      (by rw [add_zero]) ?_
    intro s y hy
    change E.shade B (x + (y + E.dir s)) - E.shade B (y + E.dir s) = _
    rw [← add_assoc,E.shade_step B hw,E.shade_step B hw,add_sub_add_right_eq_sub]
    exact hy
  let χ : H →+ Fin 3 := {
    toFun x := E.shade B x - E.shade B 0
    map_zero' := sub_self _
    map_add' := by
      intro x y
      rw [← h x y]
      abel
  }
  have h1 : χ (E.dir i.1) = 1 := by
    change E.shade B (E.dir i.1) - E.shade B 0 = 1
    have e := E.shade_forward B hw i 0
    rw [zero_add] at e
    rw [e,add_sub_cancel_left]
  refine ⟨χ,?_,fun w => (sub_add_cancel (E.shade B w) _).symm⟩
  intro y
  have hy : y = 0 ∨ y = 1 ∨ y = 2 := (by decide : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2) y
  rcases hy with rfl | rfl | rfl
  · exact ⟨0,χ.map_zero⟩
  · exact ⟨_,h1⟩
  · exact ⟨E.dir i.1 + E.dir i.1, by rw [χ.map_add,h1]; decide⟩

theorem host_coset [Fintype D] [Nonempty V] (hr : P.Regular k) (hk : 0 < k)
    (hd : Fintype.card D = 2*k) (hw : E.Boundary)
    (hs : ∀ z : H, Spans (fun s w => w + E.dir s) z) :
    ∃ (χ : H →+ Fin 3) (r : Fin 3), Function.Surjective χ ∧
      ∀ w, (¬∃ v, E.pos v = w) ↔ χ w = r := by
  obtain ⟨b⟩ := ‹Nonempty V›
  obtain ⟨s,hs'⟩ := Finset.card_pos.mp (show 0 < (P.directions b).card by rw [hr b]; exact hk)
  obtain ⟨x,hx⟩ := (P.mem_directions b s).mp hs'
  obtain ⟨B,_,ha⟩ := E.global_sides hr hd hw hx (hs _)
  obtain ⟨χ,onto,eq⟩ := E.shade_character B hw ⟨s,ha⟩ (hs 0)
  refine ⟨χ,2 - E.shade B 0,onto,fun w => ?_⟩
  rw [← E.shade_hole B,eq w,eq_sub_iff_add_eq]

end Layout
end TightCayley.Pattern
