import SharpPalette

/-! Every section has a unique point of the palette at each slot. Every
strict period projection with a complement upstairs has trivial common
period modulo the smaller subgroup. -/

namespace SharpSeries

open scoped Classical

variable {G : Type} [AddCommGroup G] {K L : AddSubgroup G} {A B D : Set G}

theorem Choice.offset (s : Choice K L B D) (z : Slot L D) :
    ∃ v : Palette K L, ∀ x ∈ B, red L x = z.val.val →
      red K x = red K (origin L z.val.val) + v.val := by
  obtain ⟨d,hd,he⟩ := z.val.property
  rw [← s.image] at hd
  obtain ⟨b,hb,eb⟩ := mem_spread_iff.mp hd
  have e := eb.trans he
  let o := origin L z.val.val
  have t : b - o ∈ L := red_eq.mp (e.trans (origin_spec _ _).symm)
  refine ⟨⟨red K (b-o),b-o,t,rfl⟩,?_⟩
  intro x hx ex
  have eq := red_eq.mpr (s.thin x hx b hb (red_eq.mp (ex.trans e.symm)))
  change red K x = red K o + red K (b-o)
  rw [eq,← map_add,show o + (b-o) = b by abel]

theorem Choice.maximal (s : Choice K L B D) {C : Set G}
    (t : Choice K L C D) (h : B ⊆ C) : B = C := by
  apply Set.Subset.antisymm h
  intro x hx
  have he := t.subset hx
  rw [← s.image] at he
  obtain ⟨b,hb,e⟩ := he
  exact move_mem s.stable hb (t.thin x hx b (h hb) e)

theorem Choice.paint (s : Choice K L B D) (h : Cover L A D) (kl : K ≤ L) :
    ∃ f : Paint K L D, selected f = B := by
  let f : Paint K L D := fun z => (s.offset z).choose
  refine ⟨f, Eq.symm (s.maximal (selected_choice f h kl) ?_)⟩
  intro x hx
  refine ⟨s.subset hx,?_⟩
  by_cases e : red L x = 0
  · have he : x - 0 ∈ L := by rw [sub_zero]; exact red_zero.mp e
    have ht := s.thin _ hx _ s.zero he
    rw [sub_zero] at ht
    rw [e,pick_zero,red_zero.mpr ht]
  · let z : Slot L D := ⟨⟨red L x,label L (s.subset hx)⟩,e⟩
    change red K x = pick f z.val.val
    rw [pick_slot]
    exact (s.offset z).choose_spec x hx rfl

theorem no_common_period (kl : K < L) (p : L ≤ phase K A) (h : Cover L A D) :
    common K A = K := by
  apply le_antisymm _ (le_common K A)
  intro x hx
  have fixed (v : Palette K L) : red K x = pick (fun _ : Slot L D => v) (red L x) := by
    let f : Paint K L D := fun _ => v
    have hc := (selected_choice f h kl.le).lift h kl.le p
    have hm := per_add (hx (selected f) hc) hc.zero
    rw [zero_add] at hm
    exact hm.2
  by_cases e : red L x ∈ labels L D ∧ red L x ≠ 0
  · exfalso
    apply kl.not_ge
    intro l hl
    let v : Palette K L := ⟨red K l,l,hl,rfl⟩
    have hv := (fixed v).symm.trans (fixed 0)
    unfold pick at hv
    rw [dite_eq_left e,dite_eq_left e] at hv
    exact red_zero.mp (add_left_cancel hv)
  · have ht := fixed 0
    unfold pick at ht
    rw [dite_eq_right e] at ht
    exact red_zero.mp ht


end SharpSeries
