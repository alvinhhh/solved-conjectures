import SharpCard

/-! Translating a tile preserves the complements, the series conditions
and every family. Cardinalities of the families then give equal weights. -/

namespace SharpSeries

variable {G : Type} [AddCommGroup G] {H K : AddSubgroup G}
variable {A B : Set G} {s : Series G} {t : Tail G}

def shift (a : G) (A : Set G) : Set G := {y | y+a ∈ A}

theorem shift_mem (a : G) {b : G} (h : b ∈ A) : b-a ∈ shift a A := by
  change b-a+a ∈ A
  rwa [sub_add_cancel]

theorem shift_zero {a : G} (h : a ∈ A) : (0 : G) ∈ shift a A := by
  change 0+a ∈ A
  rwa [zero_add]

theorem shift_back (a : G) (A : Set G) : shift (-a) (shift a A) = A := by
  ext x
  change x + -a + a ∈ A ↔ x ∈ A
  rw [add_assoc,neg_add_cancel,add_zero]

theorem Cover.shifted (c : Cover H A B) (a : G) : Cover H (shift a A) B := by
  refine ⟨c.zero,c.stable,?_,?_⟩
  · intro x
    obtain ⟨b,hb,he⟩ := c.covers (x+a)
    exact ⟨b-a,shift_mem a hb,by rwa [show x-(b-a) = x+a-b by abel]⟩
  · intro x b hb d hd h₁ h₂
    have e := c.unique (x+a) (b+a) hb (d+a) hd
      (by rwa [add_sub_add_right_eq_sub]) (by rwa [add_sub_add_right_eq_sub])
    rwa [add_sub_add_right_eq_sub] at e

theorem shift_cover (a : G) : Cover H (shift a A) B ↔ Cover H A B :=
  ⟨fun h => (shift_back a A) ▸ h.shifted (-a),fun h => h.shifted a⟩

theorem shift_codes (a : G) (H : AddSubgroup G) (A : Set G) :
    codes H (shift a A) = codes H A := by
  ext B
  exact shift_cover a

theorem shift_family (a : G) (s : Series G) (A : Set G) : family (shift a A) s = family A s := by
  ext B
  exact and_congr (shift_cover a) Iff.rfl

theorem shift_phase (a : G) (H : AddSubgroup G) (A : Set G) :
    phase H (shift a A) = phase H A := by
  have e (x : G) : x ∈ spread H (shift a A) ↔ x+a ∈ spread H A := by
    constructor
    · rintro ⟨b,hb,he⟩
      exact ⟨b+a,hb,by rwa [add_sub_add_right_eq_sub]⟩
    · rintro ⟨b,hb,he⟩
      exact ⟨b-a,shift_mem a hb,by rwa [show x-(b-a) = x+a-b by abel]⟩
  ext u
  constructor
  · intro h x
    have t := h (x-a)
    rw [e,e,show x-a+u+a = x+u by abel,sub_add_cancel] at t
    exact t
  · intro h x
    rw [e,e,show x+u+a = x+a+u by abel]
    exact h (x+a)

theorem Thin.shifted (h : Thin H K A) (a : G) : Thin H K (shift a A) := by
  intro b hb d hd e
  have z := h (b+a) hb (d+a) hd (by rwa [add_sub_add_right_eq_sub])
  rwa [add_sub_add_right_eq_sub] at z

theorem Valid.shifted (v : Valid A H t) (a : G) : Valid (shift a A) H t := by
  induction t generalizing H with
  | nil => exact v
  | cons b t ih =>
    obtain ⟨U,V⟩ := b
    rw [Valid] at v
    rw [Valid,shift_phase]
    exact ⟨v.1,v.2.1,v.2.2.1.shifted a,v.2.2.2.1,ih v.2.2.2.2⟩

theorem Allowed.shifted (v : Allowed A s) (a : G) : Allowed (shift a A) s :=
  ⟨by rw [shift_phase]; exact v.1,v.2.shifted a⟩

theorem shift_bound [Finite G] (v : Allowed A s) {a : G} (ha : a ∈ A) :
    bound (shift a A) s = bound A s := by
  rw [← family_card ⟨0,shift_zero ha⟩ (v.shifted a),shift_family,family_card ⟨a,ha⟩ v]


end SharpSeries
