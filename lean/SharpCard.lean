import SharpThrough

/-! Counting sections with a restriction on the projected code. -/

namespace SharpSeries

open scoped Classical

variable {G : Type} [AddCommGroup G] {H K L : AddSubgroup G}
variable {A B D : Set G} {t : Tail G} {s : Series G}

def liftKept (kl : K ≤ L) (p : L ≤ phase K A) (t : Tail G)
    (w : Σ d : retained L A t, Paint K L d.val) : through K L A t := by
  have h := selected_choice w.2 w.1.property.1 kl
  exact ⟨selected w.2,h.lift w.1.property.1 kl p,by rw [h.image]; exact w.1.property.2⟩

theorem liftKept_bijective (kl : K ≤ L) (p : L ≤ phase K A) (t : Tail G) :
    Function.Bijective (liftKept kl p t) := by
  constructor
  · rintro ⟨d,f⟩ ⟨c,g⟩ e
    have eq : selected f = selected g := congrArg Subtype.val e
    have he : d = c := by
      apply Subtype.ext
      rw [← (selected_choice f d.property.1 kl).image,
          ← (selected_choice g c.property.1 kl).image,eq]
    subst c
    have same := selected_injective d.property.1 eq
    rw [same]
  · rintro ⟨B,hB⟩
    have proj := through_project kl p hB
    obtain ⟨f,he⟩ := (hB.1.section p).paint proj.1 kl
    exact ⟨⟨⟨_,proj⟩,f⟩,Subtype.ext he⟩

variable [Finite G]

theorem through_card (kl : K ≤ L) (p : L ≤ phase K A) (t : Tail G) :
    Nat.card (through K L A t) = factor K L A * Nat.card (retained L A t) := by
  let := Fintype.ofFinite (retained L A t)
  have e := Nat.card_eq_of_bijective _ (liftKept_bijective kl p t)
  rw [← e,Nat.card_sigma]
  have same (d : retained L A t) : Nat.card (Paint K L d.val) = factor K L A :=
    paint_card K d.property.1
  simp only [same,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card,
    Nat.mul_comm]

theorem retained_card (ha : A.Nonempty) (v : Valid A H t) :
    Nat.card (retained H A t) = weight A t := by
  induction t generalizing H with
  | nil =>
    rw [Valid] at v
    have eq : retained H A [] = codes H A := by
      ext B
      exact ⟨fun h => h.1,fun h => ⟨h,trivial⟩⟩
    rw [eq,v,weight]
    exact count_top ha
  | cons a t ih =>
    obtain ⟨K,L⟩ := a
    rw [retained_eq v,weight]
    rw [Valid] at v
    obtain ⟨_,kl,_,p,u⟩ := v
    rw [through_card kl.le p,ih u]

theorem retained_nonempty (ha : A.Nonempty) (v : Valid A H t) :
    (retained H A t).Nonempty := by
  have h := weight_pos A t
  rw [← retained_card ha v,Nat.card_pos_iff] at h
  obtain ⟨d⟩ := h.1
  exact ⟨d.val,d.property⟩

theorem family_card (ha : A.Nonempty) (v : Allowed A s) :
    Nat.card (family A s) = bound A s := by
  rw [family_eq v,through_card bot_le v.1,retained_card ha v.2,bound]


end SharpSeries
