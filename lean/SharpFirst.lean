import SharpCard

/-! Even the sections above a single retained complement are sufficient
to recover the initial injection kernel. -/

namespace SharpSeries

open scoped Classical

variable {G : Type} [AddCommGroup G] {H K L U V : AddSubgroup G}
variable {A D : Set G} {t w : Tail G} {x : G}

theorem section_detect (kl : K < L) (p : L ≤ phase K A) (h : D ∈ retained L A t)
    (all : ∀ B ∈ through K L A t, x ∈ B) : x ∈ K := by
  have fixed (v : Palette K L) : red K x = pick (fun _ : Slot L D => v) (red L x) := by
    let f : Paint K L D := fun _ => v
    have sec := selected_choice f h.1 kl.le
    have hc := sec.lift h.1 kl.le p
    have hb : selected f ∈ through K L A t := ⟨hc,by rw [sec.image]; exact h.2⟩
    exact (all _ hb).2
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

variable [Finite G]

theorem first_iff (ha : A.Nonempty) (v : Valid A H ((K,L)::t)) :
    (∀ B ∈ retained H A ((K,L)::t), x ∈ B) ↔ x ∈ K := by
  rw [retained_eq v]
  rw [Valid] at v
  obtain ⟨_,kl,_,p,u⟩ := v
  obtain ⟨D,hD⟩ := retained_nonempty ha u
  refine ⟨section_detect kl p hD,?_⟩
  intro hx B hB
  simpa only [zero_add] using per_add (hB.1.stable hx) hB.1.zero

theorem reverse_inclusion (ha : A.Nonempty) (v : Valid A H ((K,L)::t))
    (u : Valid A H ((U,V)::w)) (sub : retained H A ((K,L)::t) ⊆ retained H A ((U,V)::w)) :
    U ≤ K := by
  intro x hx
  exact (first_iff ha v).mp fun B h => (first_iff ha u).mpr hx B (sub h)


end SharpSeries
