import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-! Finite pattern counts on the ordered pairs of a fixed image. -/

namespace VtOrbital

open scoped Classical

variable {D C L : Type*}

/-- An assignment on the observed pairs, constant on color classes and compatible
with reversal. No labels are assigned to unobserved colors. -/
abbrev Pattern (color : D → C) (swap : D → D) (rev : L → L) :=
  { f : D → L // (∀ x y, color x = color y → f x = f y) ∧
    ∀ x, f (swap x) = rev (f x) }

variable {color : D → C} {swap : D → D} {rev : L → L}

private noncomputable def readColor (blank : L) (p : Pattern color swap rev) (c : C) : L :=
  if h : ∃ x, color x = c then p.val h.choose else blank

private theorem readColor_at (blank : L) (p : Pattern color swap rev) (x : D) :
    readColor blank p (color x) = p.val x := by
  have h : ∃ y, color y = color x := ⟨x, rfl⟩
  rw [readColor, dite_eq_left h]
  exact p.property.1 _ _ h.choose_spec

/-- Knowing the smaller side of each transpose pair determines the pattern.
If the color is fixed, any admissible label must be fixed too. -/
private theorem recover {n : ℕ} {t : C → C} (ht : Function.Involutive t)
    (hs : ∀ x, color (swap x) = t (color x))
    (hr : Function.Injective rev)
    (hf : ∀ a b, rev a = a → rev b = b → a = b)
    (rank : C → Fin n) (hinj : Function.Injective rank)
    (p q : Pattern color swap rev)
    (h : ∀ x, rank (color x) < rank (t (color x)) → p.val x = q.val x) :
    p = q := by
  apply Subtype.ext
  funext x
  rcases lt_trichotomy (rank (color x)) (rank (t (color x))) with lt | eq | gt
  · exact h x lt
  · have e : color (swap x) = color x := (hs x).trans (hinj eq).symm
    apply hf
    · exact (p.property.2 x).symm.trans (p.property.1 _ _ e)
    · exact (q.property.2 x).symm.trans (q.property.1 _ _ e)
  · apply hr
    rw [← p.property.2, ← q.property.2]
    apply h
    rw [hs, ht]
    exact gt

variable [Fintype D] [Fintype C] [Fintype L]

/-- Cardinality of the subtype of admissible assignments, counting each function once. -/
noncomputable def patternCount (color : D → C) (swap : D → D) (rev : L → L) : ℕ :=
  Fintype.card (Pattern color swap rev)

/-- Two patterns fit in one function on colors. The first uses the lower-ranked
color of each pair, and the second uses the higher-ranked color. -/
theorem card_sq_le (blank : L) {t : C → C} (ht : Function.Involutive t)
    (hs : ∀ x, color (swap x) = t (color x))
    (hr : Function.Injective rev)
    (hf : ∀ a b, rev a = a → rev b = b → a = b) :
    patternCount color swap rev ^ 2 ≤ Fintype.card L ^ Fintype.card C := by
  unfold patternCount
  let rank := Fintype.equivFin C
  let pack : Pattern color swap rev × Pattern color swap rev → C → L :=
    fun p c => if rank c < rank (t c) then readColor blank p.1 c else readColor blank p.2 c
  have inj : Function.Injective pack := by
    intro p q e
    apply Prod.ext
    · apply recover ht hs hr hf rank rank.injective
      intro x lt
      have a := congrFun e (color x)
      simp only [pack, ite_eq_left lt, readColor_at] at a
      exact a
    · apply recover ht hs hr hf (rank ∘ t) (rank.injective.comp ht.injective)
      intro x gt
      change rank (t (color x)) < rank (t (t (color x))) at gt
      rw [ht (color x)] at gt
      have a := congrFun e (color x)
      simp only [pack, ite_eq_right (not_lt_of_gt gt), readColor_at] at a
      exact a
  simpa only [Fintype.card_prod, Fintype.card_fun, pow_two] using
    Fintype.card_le_of_injective pack inj

/-- Boolean labels record which way the comparison goes. -/
theorem tournament_card_sq_le {t : C → C} (ht : Function.Involutive t)
    (hs : ∀ x, color (swap x) = t (color x)) :
    patternCount color swap Bool.not ^ 2 ≤ 2 ^ Fintype.card C := by
  have hr : Function.Involutive Bool.not := by intro a; cases a <;> rfl
  have hf : ∀ a b : Bool, (!a) = a → (!b) = b → a = b := by
    intro a b h
    cases a <;> contradiction
  have bound := card_sq_le (color := color) (swap := swap) (rev := Bool.not)
    false ht hs hr.injective hf
  rw [Fintype.card_bool] at bound
  exact bound

/-- For an induced oriented pattern, none means neither arc occurs. -/
theorem oriented_card_sq_le {t : C → C} (ht : Function.Involutive t)
    (hs : ∀ x, color (swap x) = t (color x)) :
    patternCount color swap (Option.map Bool.not) ^ 2 ≤ 3 ^ Fintype.card C := by
  have hr : Function.Involutive (Option.map Bool.not) := by
    rintro (_ | (_ | _)) <;> rfl
  have hf : ∀ a b : Option Bool, a.map Bool.not = a → b.map Bool.not = b → a = b := by
    rintro (_ | (_ | _)) (_ | (_ | _)) ha hb <;> first | rfl | contradiction
  have bound := card_sq_le (color := color) (swap := swap) (rev := Option.map Bool.not)
    none ht hs hr.injective hf
  rw [Fintype.card_option, Fintype.card_bool] at bound
  exact bound

#print axioms card_sq_le
#print axioms tournament_card_sq_le
#print axioms oriented_card_sq_le

end VtOrbital

/-! The fixed-injection bounds in terms of host order. -/

namespace VtOrbital

open scoped Classical

variable {X H C : Type*}

/-- Ordered pairs of distinct vertices. -/
abbrev OffDiag (X : Type*) := { p : X × X // p.1 ≠ p.2 }

/-- Reverse an observed ordered pair. -/
def transpose (p : OffDiag X) : OffDiag X := ⟨(p.val.2, p.val.1), Ne.symm p.property⟩

/-- Restrict the host coloring along a fixed injection of the labelled vertices. -/
def imageColor (orb : OffDiag H → C) (i : X ↪ H) (p : OffDiag X) : C :=
  orb ⟨(i p.val.1, i p.val.2), fun e => p.property (i.injective e)⟩

variable {orb : OffDiag H → C}

private theorem image_transpose (i : X ↪ H) {t : C → C}
    (hs : ∀ p, orb (transpose p) = t (orb p)) (p : OffDiag X) :
    imageColor orb i (transpose p) = t (imageColor orb i p) :=
  hs ⟨(i p.val.1, i p.val.2), fun e => p.property (i.injective e)⟩

variable [Fintype H] [Fintype C]

/-- Covering all off-diagonal colors in one row leaves one slot for the diagonal. -/
theorem row_bound (base : H)
    (row : ∀ c, ∃ y : H, ∃ h : base ≠ y, orb ⟨(base, y), h⟩ = c) :
    Fintype.card C ≤ Fintype.card H - 1 := by
  let entry : H → Option C := fun y =>
    if h : base ≠ y then some (orb ⟨(base, y), h⟩) else none
  have onto : Function.Surjective entry := by
    rintro (_ | c)
    · exact ⟨base, by simp [entry]⟩
    · obtain ⟨y, h, e⟩ := row c
      exact ⟨y, by simp only [entry, dite_eq_left h, e]⟩
  have bound := Fintype.card_le_of_surjective entry onto
  rw [Fintype.card_option] at bound
  exact Nat.le_sub_one_of_lt bound

variable [Fintype X]

/-- Squared number of labelled tournament patterns for this injection. -/
theorem fixed_injection_tournament (i : X ↪ H) (base : H)
    (row : ∀ c, ∃ y : H, ∃ h : base ≠ y, orb ⟨(base, y), h⟩ = c)
    {t : C → C} (ht : Function.Involutive t)
    (hs : ∀ p, orb (transpose p) = t (orb p)) :
    patternCount (imageColor orb i) transpose Bool.not ^ 2 ≤
      2 ^ (Fintype.card H - 1) :=
  (tournament_card_sq_le ht (image_transpose i hs)).trans
    (Nat.pow_le_pow_right (by decide) (row_bound base row))

/-- Squared number of labelled induced oriented patterns for this injection. -/
theorem fixed_injection_oriented (i : X ↪ H) (base : H)
    (row : ∀ c, ∃ y : H, ∃ h : base ≠ y, orb ⟨(base, y), h⟩ = c)
    {t : C → C} (ht : Function.Involutive t)
    (hs : ∀ p, orb (transpose p) = t (orb p)) :
    patternCount (imageColor orb i) transpose (Option.map Bool.not) ^ 2 ≤
      3 ^ (Fintype.card H - 1) :=
  (oriented_card_sq_le ht (image_transpose i hs)).trans
    (Nat.pow_le_pow_right (by decide) (row_bound base row))

#print axioms row_bound
#print axioms fixed_injection_tournament
#print axioms fixed_injection_oriented

end VtOrbital
