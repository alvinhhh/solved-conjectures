import TightClasses
import TightGlobal
import TightPrimeGraph

/-! The exact number of classes for any fixed connected labeled input.
At a degree above the input degree every completion counted here is proper. -/

namespace TightCayley.Pattern

open scoped Classical

variable {V D : Type} {P : Pattern V D} [Finite V] [Nonempty V] [Fintype D] {k : ℕ}

attribute [local instance] Completion.group Completion.finite

namespace Completion

abbrev Classes (P : Pattern V D) := Quotient (fixing (P := P))

theorem inhabited_iff (hc : P.Connected) (hr : P.Regular k) (hk : 0 < k) :
    Nonempty (Classes P) ↔ P.Accept k := by
  rw [← recognition hc hr hk]
  constructor
  · rintro ⟨q⟩
    induction q using Quotient.inductionOn with
    | _ X => exact ⟨X.H,X.group,X.finite,X.E,X.hw⟩
  · rintro ⟨H,g,f,E,h⟩
    exact ⟨Quotient.mk _ {H := H, group := g, finite := f, E := E, hw := h}⟩

theorem strict_count (hc : P.Connected) (hr : P.Regular k) (hk : 0 < k)
    (hd : Fintype.card D < 2*k) (ha : P.Accept k) : Nat.card (Classes P) = 1 := by
  obtain ⟨_,s,_,_⟩ := has_arc hr hk
  have : Nonempty D := ⟨s⟩
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩,(inhabited_iff hc hr hk).mpr ha⟩
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro X Y
  exact Quotient.sound (X.E.completion_unique Y.E hr hd X.hw Y.hw).exists

theorem count (hc : P.Connected) (hr : P.Regular k) (hk : 0 < k) :
    Nat.card (Classes P) =
      if P.Accept k then (if Fintype.card D = 2*k then Nat.card V / 2 else 1) else 0 := by
  by_cases ha : P.Accept k
  · rw [ite_eq_left ha]
    rcases ha with ⟨lt,h⟩ | ⟨eq,B,a,hm⟩
    · rw [ite_eq_right lt.ne]
      exact strict_count hc hr hk lt (.inl ⟨lt,h⟩)
    · rw [ite_eq_left eq]
      exact endpoint_count B a hc hm
  · rw [ite_eq_right ha]
    have : IsEmpty (Classes P) := ⟨fun q => ha ((inhabited_iff hc hr hk).mp ⟨q⟩)⟩
    exact Nat.card_of_isEmpty

theorem prime_exclusion (hc : P.Connected) (hr : P.Regular k) (hk : 0 < k)
    (hd : k + 1 < Fintype.card D) (hp : (2 * Fintype.card D - k).Prime) :
    IsEmpty (Classes P) := by
  obtain ⟨_,s,_,_⟩ := has_arc hr hk
  have : Nonempty D := ⟨s⟩
  refine ⟨fun q => ?_⟩
  obtain ⟨A,g,f,L,hw⟩ := (recognition hc hr hk).mpr ((inhabited_iff hc hr hk).mp ⟨q⟩)
  have := L.prime_defect hw hr (by omega) hp
  omega

end Completion
end TightCayley.Pattern
