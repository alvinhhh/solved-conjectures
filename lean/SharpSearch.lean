import SharpUnique

/-! A bounded test for sharpness. After the first failure the output list
cannot be valid. The test is a specification using all quotient complements. -/

namespace SharpSeries

open scoped Classical

variable {G : Type} [AddCommGroup G]
variable {H K : AddSubgroup G} {A : Set G} {s : Series G} {t : Tail G}

noncomputable def walk (A : Set G) (H : AddSubgroup G) : ℕ → Tail G
  | 0 => []
  | n+1 =>
    if H = ⊤ then [] else
      (common H A,phase (common H A) A) :: walk A (phase (common H A) A) n

theorem walk_valid {n : ℕ} (h : Valid A H (walk A H n)) :
    Driven A H (walk A H n) := by
  induction n generalizing H with
  | zero => exact h
  | succ n ih =>
    by_cases e : H = ⊤
    · rw [walk,ite_eq_left e,Driven]
      exact e
    rw [walk,ite_eq_right e,Valid] at h
    rw [walk,ite_eq_right e,Driven]
    exact ⟨h.1,h.2.1,rfl,rfl,ih h.2.2.2.2⟩

theorem Driven.walk {n : ℕ} (h : Driven A H t) (len : t.length ≤ n) :
    SharpSeries.walk A H n = t := by
  induction n generalizing t H with
  | zero =>
    have e := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    rw [e,SharpSeries.walk]
  | succ n ih =>
    cases t with
    | nil =>
      rw [Driven] at h
      rw [SharpSeries.walk,ite_eq_left h]
    | cons a t =>
      obtain ⟨K,L⟩ := a
      rw [Driven] at h
      obtain ⟨hk,_,he,hf,ht⟩ := h
      have hn : H ≠ ⊤ := (lt_of_lt_of_le hk le_top).ne
      have ls : t.length ≤ n := Nat.le_of_succ_le_succ len
      rw [SharpSeries.walk,ite_eq_right hn,← he,← hf,ih ht ls]

variable [Finite G]

theorem card_strict (h : H < K) : Nat.card H < Nat.card K := by
  let f : H → K := fun x => ⟨x.val,h.le x.property⟩
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun z : K => z.val) e)
  apply lt_of_le_of_ne (Nat.card_le_card_of_injective f inj)
  intro e
  have hs := ((Nat.bijective_iff_injective_and_card f).mpr ⟨inj,e⟩).surjective
  apply h.not_ge
  intro x hx
  obtain ⟨y,ey⟩ := hs ⟨x,hx⟩
  have ey' : y.val = x := congrArg (fun z : K => z.val) ey
  exact ey' ▸ y.property

theorem Valid.length (h : Valid A H t) : t.length + Nat.card H ≤ Nat.card G := by
  induction t generalizing H with
  | nil =>
    rw [List.length_nil,zero_add]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  | cons a t ih =>
    obtain ⟨K,L⟩ := a
    rw [Valid] at h
    have hc := card_strict (h.1.trans h.2.1)
    have ht := ih h.2.2.2.2
    rw [List.length_cons]
    omega

noncomputable def candidate (A : Set G) : Series G :=
  (phase ⊥ A,walk A (phase ⊥ A) (Nat.card G))

theorem Greedy.candidate_eq (h : Greedy A s) : candidate A = s := by
  have hl : s.2.length ≤ Nat.card G :=
    le_trans (Nat.le_add_right _ _) h.allowed.2.length
  have e := h.2.walk hl
  rw [h.1] at e
  exact Prod.ext h.1.symm e

theorem candidate_iff (ha : A.Nonempty) :
    Allowed A (candidate A) ↔ ∃ r : Series G, Allowed A r ∧ bound A r = count ⊥ A := by
  constructor
  · intro h
    have g : Greedy A (candidate A) := ⟨rfl,walk_valid h.2⟩
    exact ⟨_,h,g.exact_count ha⟩
  · rintro ⟨r,hr,he⟩
    rw [(hr.force ha he).candidate_eq]
    exact hr


end SharpSeries
