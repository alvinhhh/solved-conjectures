import SharpSize
import SharpSections

/-! A palette consists of the small cosets inside the large identity coset.
The slots are the nonzero occupied large cosets. -/

namespace SharpSeries

open scoped Classical

variable {G : Type} [AddCommGroup G] {K L : AddSubgroup G} {A B D : Set G}

abbrev Palette (K L : AddSubgroup G) := ↥(L.map (red K))

abbrev Slot (L : AddSubgroup G) (D : Set G) := {z : labels L D // z.val ≠ 0}

abbrev Paint (K L : AddSubgroup G) (D : Set G) := Slot L D → Palette K L

noncomputable def origin (L : AddSubgroup G) (z : G ⧸ L) : G :=
  (red_surj L z).choose

theorem origin_spec (L : AddSubgroup G) (z : G ⧸ L) : red L (origin L z) = z :=
  (red_surj L z).choose_spec

noncomputable def pick (f : Paint K L D) (z : G ⧸ L) : G ⧸ K :=
  if h : z ∈ labels L D ∧ z ≠ 0 then
    red K (origin L z) + (f ⟨⟨z,h.1⟩,h.2⟩).val
  else 0

def selected (f : Paint K L D) : Set G :=
  {x | x ∈ D ∧ red K x = pick f (red L x)}

theorem pick_zero (f : Paint K L D) : pick f 0 = 0 := by
  unfold pick
  exact dite_eq_right (fun h => h.2 rfl)

theorem pick_slot (f : Paint K L D) (z : Slot L D) :
    pick f z.val.val = red K (origin L z.val.val) + (f z).val := by
  unfold pick
  exact dite_eq_left ⟨z.val.property,z.property⟩

theorem selected_surj (f : Paint K L D) (h : Cover L A D)
    {z : G ⧸ L} (hz : z ∈ labels L D) :
    ∃ x ∈ selected f, red L x = z := by
  by_cases e : z = 0
  · subst z
    exact ⟨0,⟨h.zero,by rw [map_zero,map_zero,pick_zero]⟩,map_zero _⟩
  let u : Slot L D := ⟨⟨z,hz⟩,e⟩
  obtain ⟨l,hl,he⟩ := (f u).property
  let x := origin L z + l
  have hx : red L x = z := by
    rw [show x = origin L z + l from rfl,map_add,origin_spec,red_zero.mpr hl,add_zero]
  refine ⟨x,⟨(stable_label h.stable).mp (hx.symm ▸ hz),?_⟩,hx⟩
  rw [hx]
  change red K (origin L z + l) = pick f u.val.val
  rw [map_add,pick_slot,he]

theorem selected_choice (f : Paint K L D) (h : Cover L A D) (kl : K ≤ L) :
    Choice K L (selected f) D := by
  constructor
  · exact ⟨h.zero,by rw [map_zero,map_zero,pick_zero]⟩
  · apply le_per_iff.mpr
    rintro x ⟨hx,ex⟩ k hk
    refine ⟨per_add (h.stable (kl hk)) hx,?_⟩
    rw [map_add,map_add,red_zero.mpr hk,red_zero.mpr (kl hk),add_zero,add_zero,ex]
  · intro x hx y hy he
    apply red_eq.mp
    rw [hx.2,hy.2,red_eq.mpr he]
  · apply Set.Subset.antisymm
    · rintro x ⟨y,hy,he⟩
      exact move_mem h.stable hy.1 he
    · intro x hx
      obtain ⟨y,hy,he⟩ := selected_surj f h (label L hx)
      exact ⟨y,hy,red_eq.mp he.symm⟩

theorem selected_injective (h : Cover L A D) :
    Function.Injective (selected (K := K) (L := L) (D := D)) := by
  intro f g he
  funext u
  obtain ⟨x,hx,hz⟩ := selected_surj f h u.val.property
  have hy : x ∈ selected g := he ▸ hx
  have e := hx.2.symm.trans hy.2
  rw [hz,pick_slot,pick_slot] at e
  exact Subtype.ext (add_left_cancel e)


end SharpSeries
