import Init

set_option autoImplicit false
set_option warningAsError true

namespace ConjugacyCoordinates

universe u

class Semigroup (S : Type u) extends Mul S where
  assoc : ∀ a b c : S, a * b * c = a * (b * c)

variable {S : Type u} [Semigroup S]

-- A fresh identity is harmless even when S already has an identity.
def actL : Option S → S → S
  | none, a => a
  | some t, a => t * a

def actR : S → Option S → S
  | a, none => a
  | a, some t => a * t

def compose : Option S → Option S → Option S
  | none, v => v
  | some x, none => some x
  | some x, some y => some (x * y)

def IsZero (z : S) : Prop := ∀ x : S, z * x = z ∧ x * z = z

def SameAnn (a b : S) : Prop :=
  ∀ z : S, IsZero z → ∀ t : Option S, actL t a = z ↔ actL t b = z

def Carries (a b : S) (v : Option S) : Prop :=
  actR a v = actL v b ∧ SameAnn a (actR a v)

def C (a b : S) : Prop :=
  (∃ v, Carries a b v) ∧ (∃ w, Carries b a w)

-- The only additional swaps involving a fresh identity are loops.
inductive Primary (a : S) : S → Prop where
  | refl : Primary a a
  | swap {x y : S} : Primary a (x * y) → Primary a (y * x)

def Separates (R T : S → S → Prop) : Prop :=
  ∀ a b, R a b → T a b → a = b

def Full (R T : S → S → Prop) : Prop :=
  Separates R T ∧ ∀ a b, ∃ x, R a x ∧ T b x

def CommonMultiplier (S : Type u) [Semigroup S] : Prop :=
  ∀ a b : S, ∃ t : Option S, actR a t = actR b t

private theorem ll (v w : Option S) (a : S) :
    actL (compose v w) a = actL v (actL w a) := by
  cases v <;> cases w <;> first | rfl | exact Semigroup.assoc _ _ _

private theorem rr (a : S) (v w : Option S) :
    actR (actR a v) w = actR a (compose v w) := by
  cases v <;> cases w <;> first | rfl | exact Semigroup.assoc _ _ _

private theorem lr (v : Option S) (a : S) (w : Option S) :
    actR (actL v a) w = actL v (actR a w) := by
  cases v <;> cases w <;> first | rfl | exact Semigroup.assoc _ _ _

private theorem zeroR {z : S} (hz : IsZero z) (v : Option S) :
    actR z v = z := by
  cases v with
  | none => rfl
  | some t => exact (hz t).1

private theorem zeroL {z : S} (hz : IsZero z) (v : Option S) :
    actL v z = z := by
  cases v with
  | none => rfl
  | some t => exact (hz t).2

private theorem chain {a b c : S} {v w : Option S}
    (h : Carries a b v) (k : Carries b c w) :
    Carries a c (compose v w) := by
  constructor
  · rw [← rr, h.1, lr, k.1, ll]
  · intro z hz t
    rw [← rr, h.1, lr]
    have e := k.2 z hz (compose t v)
    rw [ll, ll] at e
    have d := h.2 z hz t
    rw [h.1] at d
    exact d.trans e

private theorem cRefl (a : S) : C a a := by
  have h : Carries a a none := ⟨rfl, fun _ _ _ => Iff.rfl⟩
  exact ⟨⟨none, h⟩, ⟨none, h⟩⟩

private theorem cTrans {a b c : S} (h : C a b) (k : C b c) : C a c := by
  obtain ⟨⟨v, hv⟩, ⟨w, hw⟩⟩ := h
  obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := k
  exact ⟨⟨compose v r, chain hv hr⟩, ⟨compose s w, chain hs hw⟩⟩

theorem c_equivalence : Equivalence (C (S := S)) :=
  ⟨cRefl, fun h => ⟨h.2, h.1⟩, fun h k => cTrans h k⟩

private theorem pTrans {a b c : S} (h : Primary a b) (k : Primary b c) :
    Primary a c := by
  induction k with
  | refl => exact h
  | swap _ ih => exact .swap ih

theorem primary_equivalence : Equivalence (Primary (S := S)) := by
  refine ⟨fun _ => .refl, ?_, fun h k => pTrans h k⟩
  intro a b h
  induction h with
  | refl => exact .refl
  | swap _ ih => exact pTrans (.swap .refl) ih

-- For equivalences this is the representative form of bijectivity.
theorem full_iff_unique {A : Type u} {R T : A → A → Prop} (hr : Equivalence R)
    (ht : Equivalence T) :
    Full R T ↔ ∀ a b, ∃ x, (R a x ∧ T b x) ∧ ∀ y, R a y → T b y → y = x := by
  constructor
  · intro h a b
    obtain ⟨x, hx, kx⟩ := h.2 a b
    exact ⟨x, ⟨hx, kx⟩, fun y hy ky =>
      h.1 y x (hr.trans (hr.symm hy) hx) (ht.trans (ht.symm ky) kx)⟩
  · intro h
    constructor
    · intro a b hab kab
      obtain ⟨x, _, hx⟩ := h a a
      exact (hx a (hr.refl a) (ht.refl a)).trans (hx b hab kab).symm
    · intro a b
      obtain ⟨x, hx, _⟩ := h a b
      exact ⟨x, hx⟩

theorem primary_le_c_without_zero (hn : ∀ z : S, ¬ IsZero z)
    {a b : S} (h : Primary a b) : C a b := by
  induction h with
  | refl => exact cRefl _
  | @swap x y _ ih =>
    have step (r s : S) : Carries (r * s) (s * r) (some r) :=
      ⟨Semigroup.assoc r s r, fun z hz => (hn z hz).elim⟩
    exact cTrans ih ⟨⟨some x, step x y⟩, ⟨some y, step y x⟩⟩

private theorem pEq (hc : ∀ x y : S, x * y = y * x)
    {a b : S} (h : Primary a b) : a = b := by
  induction h with
  | refl => rfl
  | swap _ ih => exact ih.trans (hc _ _)

theorem full_without_zero (hn : ∀ z : S, ¬ IsZero z) :
    Full (C (S := S)) Primary ↔
      (∀ x y : S, x * y = y * x) ∧ CommonMultiplier S := by
  have commute (hc : ∀ x y : S, x * y = y * x) (a : S) (t : Option S) :
      actL t a = actR a t := by
    cases t with
    | none => rfl
    | some v => exact hc v a
  constructor
  · intro h
    have eqP : ∀ a b : S, Primary a b → a = b :=
      fun a b p => h.1 a b (primary_le_c_without_zero hn p) p
    have hc : ∀ x y : S, x * y = y * x :=
      fun x y => eqP (x * y) (y * x) (.swap .refl)
    refine ⟨hc, ?_⟩
    intro a b
    obtain ⟨x, hx, px⟩ := h.2 a b
    obtain ⟨t, ht⟩ := hx.1
    rw [← eqP b x px] at ht
    exact ⟨t, ht.1.trans (commute hc b t)⟩
  · rintro ⟨hc, hm⟩
    refine ⟨fun _ _ _ p => pEq hc p, ?_⟩
    intro a b
    obtain ⟨t, ht⟩ := hm a b
    have ann (x : S) : SameAnn x (actR x t) := fun z hz => (hn z hz).elim
    exact ⟨b, ⟨⟨t, ht.trans (commute hc b t).symm, ann a⟩,
      ⟨t, ht.symm.trans (commute hc a t).symm, ann b⟩⟩, .refl⟩

theorem zero_class {z a : S} (hz : IsZero z) (h : C z a) : a = z := by
  obtain ⟨v, hv⟩ := h.2
  exact (hv.2 z hz none).mpr (hv.1.trans (zeroL hz v))

theorem full_forces_one_column {z : S} (hz : IsZero z)
    {T : S → S → Prop} (h : Full C T) (b : S) : T b z := by
  obtain ⟨x, hx, tx⟩ := h.2 z b
  rw [zero_class hz hx] at tx
  exact tx

-- Index n denotes the positive power n + 1.
def powPos (a : S) : Nat → S
  | 0 => a
  | n + 1 => powPos a n * a

def NilAt (z : S) : Prop := ∀ a : S, ∃ n, powPos a n = z

private theorem turnPower (x y : S) (n : Nat) :
    powPos (y * x) (n + 1) = y * powPos (x * y) n * x := by
  induction n with
  | zero =>
    change y * x * (y * x) = y * (x * y) * x
    rw [← Semigroup.assoc (y * x) y x, Semigroup.assoc y x y]
  | succ n ih =>
    change powPos (y * x) (n + 1) * (y * x) =
      y * (powPos (x * y) n * (x * y)) * x
    rw [ih, ← Semigroup.assoc (y * powPos (x * y) n * x) y x,
      Semigroup.assoc (y * powPos (x * y) n) x y,
      Semigroup.assoc y (powPos (x * y) n) (x * y)]

theorem nil_of_primary_zero {z : S} (hz : IsZero z)
    (h : ∀ a : S, Primary z a) : NilAt z := by
  intro a
  induction h a with
  | refl => exact ⟨0, rfl⟩
  | @swap x y _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by rw [turnPower, hn, (hz y).2, (hz x).1]⟩

private theorem descend {z a p : S} (hz : IsZero z)
    (hc : a * p = p * a) (ha : SameAnn a (a * p))
    (n : Nat) (h : powPos p n * a = z) : a = z := by
  induction n with
  | zero => exact (ha z hz none).mpr (hc.trans h)
  | succ n ih =>
    apply ih
    apply (ha z hz (some (powPos p n))).mpr
    change powPos p n * (a * p) = z
    rw [hc, ← Semigroup.assoc]
    exact h

private theorem nilLoop {z a b : S} (hz : IsZero z) (hn : NilAt z)
    {v w : Option S} (hv : Carries a b v) (hw : Carries b a w)
    {p : S} (hp : compose v w = some p) : a = z := by
  have loop := chain hv hw
  rw [hp] at loop
  obtain ⟨n, he⟩ := hn p
  exact descend hz (p := p) (a := a) loop.1 loop.2 n (by rw [he, (hz a).1])

theorem c_eq_of_nil {z : S} (hz : IsZero z) (hn : NilAt z)
    {a b : S} (h : C a b) : a = b := by
  have ofZero (ha : a = z) : a = b := by
    subst a
    exact (zero_class hz h).symm
  obtain ⟨⟨v, hv⟩, ⟨w, hw⟩⟩ := h
  cases v with
  | none => exact hv.1
  | some x =>
    cases w with
    | none => exact hw.1.symm
    | some y => exact ofZero (nilLoop hz hn hv hw (p := x * y) rfl)

theorem full_with_zero {z : S} (hz : IsZero z) :
    Full (C (S := S)) Primary ↔ ∀ a : S, Primary z a := by
  constructor
  · intro h a
    exact primary_equivalence.symm (full_forces_one_column hz h a)
  · intro h
    have hn := nil_of_primary_zero hz h
    exact ⟨fun _ _ c _ => c_eq_of_nil hz hn c,
      fun a b => ⟨a, cRefl a, pTrans (primary_equivalence.symm (h b)) (h a)⟩⟩

end ConjugacyCoordinates
