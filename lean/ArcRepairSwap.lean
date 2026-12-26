import Mathlib.Logic.Equiv.Basic

set_option autoImplicit false

namespace ArcRepair

/-- The two orientations of a pair are independent. -/
structure Digraph (V : Type*) where
  arc : V → V → Prop
  loopless : ∀ v, ¬ arc v v

variable {V W : Type*} {A : Digraph V} {B : Digraph W}

/-- Adjacency forgets orientation only when locating neighbors. -/
def Digraph.Adj (A : Digraph V) (a b : V) : Prop :=
  A.arc a b ∨ A.arc b a

/-- Both possible source arcs between these two vertices avoid their respective
target arcs. -/
def Clear (A : Digraph V) (B : Digraph W) (a b : V) (s t : W) : Prop :=
  (A.arc a b → ¬ B.arc s t) ∧ (A.arc b a → ¬ B.arc t s)

theorem clear_self (A : Digraph V) (B : Digraph W) (a : V) (s t : W) :
    Clear A B a a s t :=
  ⟨fun h => (A.loopless a h).elim, fun h => (A.loopless a h).elim⟩

def Coincides (A : Digraph V) (B : Digraph W) (f : V ≃ W) (a b : V) : Prop :=
  A.arc a b ∧ B.arc (f a) (f b)

def Packs (A : Digraph V) (B : Digraph W) (f : V ≃ W) : Prop :=
  ∀ a b, A.arc a b → ¬ B.arc (f a) (f b)

def Sole (A : Digraph V) (B : Digraph W) (f : V ≃ W) (a b : V) : Prop :=
  Coincides A B f a b ∧ ∀ c d, Coincides A B f c d → c = a ∧ d = b

/-- All coincidences are incident to this vertex. -/
def Covers (A : Digraph V) (B : Digraph W) (f : V ≃ W) (v : V) : Prop :=
  ∀ a b, Coincides A B f a b → a = v ∨ b = v

theorem Sole.covers {f : V ≃ W} {a b v : V} (h : Sole A B f a b) (he : v = a ∨ v = b) :
    Covers A B f v := by
  intro c d hcd
  obtain ⟨hc, hd⟩ := h.2 c d hcd
  exact he.elim (fun e => .inl (hc.trans e.symm)) (fun e => .inr (hd.trans e.symm))

/-- Transpose two source vertices before applying the original bijection. -/
noncomputable def exchange (f : V ≃ W) (x v : V) : V ≃ W := by
  classical
  exact (Equiv.swap x v).trans f

@[simp] theorem exchange_left (f : V ≃ W) (x v : V) :
    exchange f x v x = f v := by
  classical
  simp [exchange]

@[simp] theorem exchange_right (f : V ≃ W) (x v : V) :
    exchange f x v v = f x := by
  classical
  simp [exchange]

theorem exchange_fixed (f : V ≃ W) {x v w : V} (hx : w ≠ x) (hv : w ≠ v) :
    exchange f x v w = f w := by
  classical
  simp [exchange, Equiv.swap_apply_of_ne_of_ne hx hv]

/-- The marked set is independent and avoids the reserve. Every neighbor of
the reserved position has a prescribed preimage. Only values of pin on marks
are used. The reserve may have arbitrary degree in this module. -/
structure Scheme (A : Digraph V) (B : Digraph W) where
  x : V
  u : W
  marked : V → Prop
  pin : V → W
  unmarked : ¬ marked x
  independent : ∀ z w, marked z → marked w → ¬ A.arc z w
  apart : ∀ z, marked z → ¬ A.Adj x z
  cover : ∀ t, B.Adj u t → ∃ z, marked z ∧ pin z = t

namespace Scheme

variable (L : Scheme A B)

def Free (v : V) : Prop := v ≠ L.x ∧ ¬ L.marked v

def Prescribed (f : V ≃ W) : Prop :=
  f L.x = L.u ∧ ∀ z, L.marked z → f z = L.pin z

/-- Test a move to u against every fixed prescription, in both directions. -/
def Safe (v : V) : Prop :=
  ∀ z, L.marked z → Clear A B v z L.u (L.pin z)

/-- Test the proposed image of x against the old images of its neighbors.
When v itself is a neighbor, the comparison at v is vacuous by looplessness.
The actual exchanged pair is checked separately in the proof. -/
def ReserveOK (f : V ≃ W) (v : V) : Prop :=
  ∀ w, Clear A B L.x w (f v) (f w)

def Eligible (f : V ≃ W) (v : V) : Prop := L.Safe v ∧ L.ReserveOK f v

variable {L} {f : V ≃ W} {a b v z : V}

theorem marked_ne (hz : L.marked z) : z ≠ L.x := by
  intro he
  exact L.unmarked (he ▸ hz)

theorem marked_safe (hz : L.marked z) : L.Safe z :=
  fun w hw => ⟨fun h => (L.independent z w hz hw h).elim,
    fun h => (L.independent w z hw hz h).elim⟩

theorem Prescribed.exchange_to (hf : L.Prescribed f) (v : V) :
    exchange f L.x v v = L.u :=
  (exchange_right f L.x v).trans hf.1

theorem Prescribed.marked_of_adj (hf : L.Prescribed f) {w : V}
    (h : B.Adj L.u (f w)) : L.marked w := by
  obtain ⟨z, hz, he⟩ := L.cover (f w) h
  have : z = w := f.injective ((hf.2 z hz).trans he)
  exact this ▸ hz

theorem Prescribed.reserve_gap (hf : L.Prescribed f) {w : V}
    (hw : A.Adj L.x w) : ¬ B.Adj L.u (f w) :=
  fun h => L.apart w (hf.marked_of_adj h) hw

theorem Prescribed.ends_ne (hf : L.Prescribed f) (hc : Coincides A B f a b) :
    a ≠ L.x ∧ b ≠ L.x := by
  obtain ⟨hA, hB⟩ := hc
  constructor
  · intro ha
    subst a
    rw [hf.1] at hB
    exact hf.reserve_gap (.inl hA) (.inl hB)
  · intro hb
    subst b
    rw [hf.1] at hB
    exact hf.reserve_gap (.inr hA) (.inr hB)

/-- No free image can be adjacent to u. Thus the marker test is exhaustive. -/
theorem Prescribed.safe_iff (hf : L.Prescribed f) (v : V) :
    L.Safe v ↔ ∀ w, Clear A B v w L.u (f w) := by
  constructor
  · intro h w
    constructor
    · intro ha hb
      have hm := hf.marked_of_adj (w := w) (.inl hb)
      rw [hf.2 w hm] at hb
      exact (h w hm).1 ha hb
    · intro ha hb
      have hm := hf.marked_of_adj (w := w) (.inr hb)
      rw [hf.2 w hm] at hb
      exact (h w hm).2 ha hb
  · intro h w hw
    rw [← hf.2 w hw]
    exact h w

/-- Exact local test for an exchange, even if several coincidences meet v.
No assumption on the images of the other free vertices is needed. -/
theorem Prescribed.exchange_iff (hf : L.Prescribed f) (v : V) :
    Packs A B (exchange f L.x v) ↔ Covers A B f v ∧ L.Eligible f v := by
  constructor
  · intro hp
    have pair (s t : V) : Clear A B s t (exchange f L.x v s) (exchange f L.x v t) :=
      ⟨hp s t, hp t s⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a b hc
      obtain ⟨ha, hb⟩ := hf.ends_ne hc
      by_cases hav : a = v
      · exact .inl hav
      by_cases hbv : b = v
      · exact .inr hbv
      have h := hp a b hc.1
      rw [exchange_fixed f ha hav, exchange_fixed f hb hbv] at h
      exact (h hc.2).elim
    · intro z hz
      by_cases he : z = v
      · subst z
        exact clear_self _ _ _ _ _
      have h := pair v z
      rw [hf.exchange_to, exchange_fixed f (marked_ne hz) he, hf.2 z hz] at h
      exact h
    · intro w
      by_cases hw : w = L.x
      · subst w
        exact clear_self _ _ _ _ _
      by_cases he : w = v
      · subst w
        exact ⟨fun _ => B.loopless _, fun _ => B.loopless _⟩
      have h := pair L.x w
      rw [exchange_left, exchange_fixed f hw he] at h
      exact h
  · rintro ⟨hcover, hsafe, hres⟩
    have atX (w : V) :
        Clear A B L.x w (exchange f L.x v L.x) (exchange f L.x v w) := by
      rw [exchange_left]
      by_cases hw : w = L.x
      · subst w
        exact clear_self _ _ _ _ _
      by_cases he : w = v
      · subst w
        rw [hf.exchange_to]
        exact ⟨fun ha hb => hf.reserve_gap (.inl ha) (.inr hb),
          fun ha hb => hf.reserve_gap (.inr ha) (.inl hb)⟩
      rw [exchange_fixed f hw he]
      exact hres w
    have atV (w : V) (hw : w ≠ L.x) :
        Clear A B v w (exchange f L.x v v) (exchange f L.x v w) := by
      by_cases he : w = v
      · subst w
        exact clear_self _ _ _ _ _
      rw [hf.exchange_to, exchange_fixed f hw he]
      exact (hf.safe_iff v).mp hsafe w
    intro a b ha hb
    by_cases ax : a = L.x
    · subst a
      exact (atX b).1 ha hb
    by_cases bx : b = L.x
    · subst b
      exact (atX a).2 ha hb
    by_cases av : a = v
    · subst a
      exact (atV b bx).1 ha hb
    by_cases bv : b = v
    · subst b
      exact (atV a ax).2 ha hb
    rw [exchange_fixed f ax av, exchange_fixed f bx bv] at hb
    exact (hcover a b ⟨ha, hb⟩).elim av bv

/-- For one coincidence the only tests at either endpoint are local. -/
theorem Prescribed.single_iff (hf : L.Prescribed f) (h : Sole A B f a b)
    (he : v = a ∨ v = b) :
    Packs A B (exchange f L.x v) ↔ L.Eligible f v := by
  rw [hf.exchange_iff v, and_iff_right (h.covers he)]

end Scheme

end ArcRepair

#print axioms ArcRepair.Scheme.Prescribed.exchange_iff
#print axioms ArcRepair.Scheme.Prescribed.single_iff
