import TightConcrete
import TightTriple
import TightCount

/-! The two recognition tests cover all possible degrees. -/

namespace TightCayley.Pattern

variable {V D : Type} (P : Pattern V D) [Fintype D]

def Accept (k : ℕ) : Prop :=
  (Fintype.card D < 2 * k ∧ P.Check) ∨ (Fintype.card D = 2 * k ∧ P.Matched)

variable {P} {k : ℕ}

theorem has_arc [Nonempty V] (hr : P.Regular k) (hk : 0 < k) :
    ∃ x s y, P.arc x s y := by
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨s,hs⟩ := Finset.card_pos.mp (show 0 < (P.directions x).card by rw [hr x]; exact hk)
  exact ⟨x,s,(P.mem_directions _ _).mp hs⟩

theorem recognition [Finite V] [Nonempty V]
    (hc : P.Connected) (hr : P.Regular k) (hk : 0 < k) :
    P.Realizable ↔ P.Accept k := by
  obtain ⟨x,s,y,h⟩ := has_arc hr hk
  have : Nonempty D := ⟨s⟩
  constructor
  · rintro ⟨H,A,_,L,hw⟩
    rcases (L.degree_bound hw hr h).lt_or_eq with hd | hd
    · exact .inl ⟨hd, check_iff.mpr (L.pass hr hd hw)⟩
    · exact .inr ⟨hd, L.matched hc hr hd hw h⟩
  · rintro (⟨_,ht⟩|⟨_,hm⟩)
    · obtain ⟨_,g⟩ := check_iff.mp ht
      exact g.realize hc
    · exact hm.realize hc

variable (P) [Fintype V]

/-- The numerical equality at the actual Cayley degree. -/
def TightAt (k : ℕ) : Prop :=
  ∃ (H : Type) (_ : AddCommGroup H) (_ : Fintype H) (_ : P.Layout H),
    Fintype.card V < Fintype.card H ∧
    (Fintype.card H - Fintype.card V) * Fintype.card D =
       Fintype.card V * (Fintype.card D - k)

variable {P}

theorem tight_iff [Nonempty V] (hr : P.Regular k) (hk : 0 < k) :
    P.TightAt k ↔ k < Fintype.card D ∧ P.Realizable := by
  constructor
  · rintro ⟨H,A,F,L,gt,eq⟩
    obtain ⟨_,s,_,_⟩ := has_arc hr hk
    have hp : 0 < Fintype.card D := Fintype.card_pos_iff.mpr ⟨s⟩
    have : 0 < Fintype.card V * (Fintype.card D - k) := by
      rw [← eq]
      exact Nat.mul_pos (Nat.sub_pos_of_lt gt) hp
    have hd : k < Fintype.card D := by
      by_contra h
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt h), Nat.mul_zero] at this
      omega
    exact ⟨hd,
      H,A,inferInstance,L,(L.boundary_iff hr).mpr eq⟩
  · rintro ⟨hd,H,A,fin,L,hw⟩
    let : Fintype H := Fintype.ofFinite H
    have eq := (L.boundary_iff hr).mp hw
    have pos := Nat.mul_pos (Fintype.card_pos (α := V)) (Nat.sub_pos_of_lt hd)
    have gt : Fintype.card V < Fintype.card H := by
      by_contra h
      rw [← eq, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt h), Nat.zero_mul] at pos
      omega
    exact ⟨H,A,inferInstance,L,gt,eq⟩

theorem criterion [Nonempty V] (hc : P.Connected) (hr : P.Regular k) (hk : 0 < k) :
    P.TightAt k ↔ k < Fintype.card D ∧ P.Accept k := by
  rw [tight_iff hr hk, recognition hc hr hk]

end TightCayley.Pattern
