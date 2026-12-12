import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring

/-! Directed cubical incidence. Replace the omitted color by the largest
color before taking the permutation sign. This avoids separate deletion
identities for the different indices. -/
namespace KuhnLine

open Equiv

variable {d : ℕ}

abbrev Order (d : ℕ) := Perm (Fin d)
abbrev Colors (d : ℕ) := Fin (d+1) → Fin (d+1)

/-- Dropping vertex h leaves every smaller color once. -/
def Port (L : Colors d) (h : Fin (d+1)) (P : Order (d+1)) : Prop :=
  ∀ i, P i = if i = h then Fin.last d else L i

def Complete (L : Colors d) := Function.Bijective L

def direction (π : Order d) (P : Order (d+1)) : ℤ :=
  (-1)^d * (Perm.sign π : ℤ) * (Perm.sign P : ℤ)

theorem unit_direction (π : Order d) (P : Order (d+1)) :
    direction π P = 1 ∨ direction π P = -1 := by
  let u : ℤˣ := (-1)^d * Perm.sign π * Perm.sign P
  have he : direction π P = (u : ℤ) := by simp [u, direction]
  rw [he]
  rcases Int.units_eq_one_or u with h|h <;> simp [h]

variable {L : Colors d} {h k : Fin (d+1)} {P Q : Order (d+1)}

theorem Port.at_hole (p : Port L h P) : P h = Fin.last d := by simp [p h]

theorem Port.full (p : Port L h P) : Complete L ↔ L h = Fin.last d := by
  constructor
  · intro b
    obtain ⟨i,hi⟩ := b.2 (Fin.last d)
    by_cases e : i = h
    · exact e ▸ hi
    have he : P i = P h := by rw [p i, ite_eq_right e, hi, p.at_hole]
    exact False.elim (e (P.injective he))
  · intro hh
    have he : L = ⇑P := by
      funext i
      rw [p i]
      split
      · next e => rw [e, hh]
      · rfl
    rw [Complete, he]
    exact P.bijective

theorem Port.unique (p : Port L h P) (q : Port L h Q) : P = Q := by
  ext i : 1
  rw [p i,q i]

theorem Port.other (p : Port L h P) (q : Port L k Q) (e : h ≠ k) : L h = L k := by
  obtain ⟨i,hi⟩ := P.surjective (L h)
  have ih : i ≠ h := by
    intro eq
    subst i
    have hh : Q h = Q k := by rw [q h,ite_eq_right e,← hi,p.at_hole,q.at_hole]
    exact e (Q.injective hh)
  have ik : i = k := by
    by_contra n
    have he : Q i = Q h := by
      rw [q i,ite_eq_right n,q h,ite_eq_right e,← hi,p i,ite_eq_right ih]
    exact ih (Q.injective he)
  rw [← hi,p i,ite_eq_right ih,ik]

theorem Port.pair (p : Port L h P) (e : h ≠ k) (a : L h = L k) :
    Port L k (P * swap h k) := by
  intro i
  rw [Perm.mul_apply]
  by_cases ih : i = h
  · subst i
    rw [swap_apply_left,p k,ite_eq_right e.symm,ite_eq_right e,a]
  by_cases ik : i = k
  · subst i
    rw [swap_apply_right,p.at_hole,ite_eq_left rfl]
  rw [swap_apply_of_ne_of_ne ih ik,p i,ite_eq_right ih,ite_eq_right ik]

/-- All admissible other omissions are the same vertex. -/
theorem Port.classify (p : Port L h P) (bad : ¬Complete L) :
    ∃! k, h ≠ k ∧ ∃ Q, Port L k Q := by
  obtain ⟨i,hi⟩ := P.surjective (L h)
  have ih : h ≠ i := by
    intro e
    subst i
    exact bad (p.full.mpr (hi.symm.trans p.at_hole))
  have he : L i = L h := by simpa only [p i, ite_eq_right ih.symm] using hi
  refine ⟨i,⟨ih,_,p.pair ih he.symm⟩,?_⟩
  rintro j ⟨hj,Q,q⟩
  apply P.injective
  rw [hi,p j,ite_eq_right hj.symm,p.other q hj]

theorem Port.opposite (p : Port L h P) (q : Port L k Q) (e : h ≠ k) (π : Order d) :
    direction π Q = -direction π P := by
  rw [q.unique (p.pair e (p.other q e)), direction, direction,
      map_mul,Perm.sign_swap e]
  simp

theorem complete_port (b : Complete L) : ∃! h, ∃ P, Port L h P := by
  obtain ⟨i,hi⟩ := b.2 (Fin.last d)
  refine ⟨i,⟨Equiv.ofBijective L b,?_⟩,?_⟩
  · intro j
    change L j = _
    split
    · next e => rw [e,hi]
    · rfl
  · rintro j ⟨Q,q⟩
    exact b.1 ((q.full.mp b).trans hi.symm)

end KuhnLine

#print axioms KuhnLine.Order
#print axioms KuhnLine.Colors
#print axioms KuhnLine.Port
#print axioms KuhnLine.Complete
#print axioms KuhnLine.direction
#print axioms KuhnLine.unit_direction
#print axioms KuhnLine.Port.at_hole
#print axioms KuhnLine.Port.full
#print axioms KuhnLine.Port.unique
#print axioms KuhnLine.Port.other
#print axioms KuhnLine.Port.pair
#print axioms KuhnLine.Port.classify
#print axioms KuhnLine.Port.opposite
#print axioms KuhnLine.complete_port
