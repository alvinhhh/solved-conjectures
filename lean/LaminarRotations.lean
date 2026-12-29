import LaminarConsistency
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Interval.Finset.Fin

namespace LaminarConsistency

open Finset
open scoped Classical

noncomputable section

private abbrev Rotation := Fin 11 × Fin 17 × Fin 5
private abbrev Label := Fin 17 ⊕ Bool

private def rotations : Fin 935 ≃ Rotation :=
  Fintype.equivOfCardEq (by simp [Rotation])

private def outerIdx (i : Fin 5) : Fin 19 := ⟨i.val, by omega⟩

/-- The two distinguished candidates get Boolean labels. The remaining
    candidates get the positions of a cycle. -/
private theorem relabel (i j : Fin 5) (h : i ≠ j) :
    ∃ e : Fin 19 ≃ Label, e (outerIdx i) = .inr false ∧ e (outerIdx j) = .inr true := by
  let e₀ : Fin 19 ≃ Label := Fintype.equivOfCardEq (by simp [Label])
  let e₁ := e₀.trans (Equiv.swap (e₀ (outerIdx i)) (.inr false))
  have hi : e₁ (outerIdx i) = .inr false := by simp [e₁]
  have hne : Sum.inr false ≠ e₁ (outerIdx j) := by
    rw [← hi]
    exact fun he => h (Fin.ext (congrArg (fun d : Fin 19 => d.val) (e₁.injective he)))
  refine ⟨e₁.trans (Equiv.swap (e₁ (outerIdx j)) (.inr true)), ?_, ?_⟩
  · rw [Equiv.trans_apply, hi, Equiv.swap_apply_of_ne_of_ne hne (by simp)]
  · simp

private theorem countBy {α β : Type} [Fintype α] (e : α ≃ β)
    (p : α → Prop) [DecidablePred p] (s : Finset β)
    (hs : ∀ a, p a ↔ e a ∈ s) :
    (univ.filter p).card = s.card := by
  refine card_bij (fun a _ => e a) ?_ ?_ ?_
  · intro a ha
    exact (hs a).mp (mem_filter.mp ha).2
  · exact fun _ _ _ _ he => e.injective he
  · intro b hb
    refine ⟨e.symm b, mem_filter.mpr ⟨mem_univ _, (hs _).mpr ?_⟩, e.apply_symm_apply b⟩
    simpa using hb

private def lowCol (f : Fin 11) : Finset (Fin 935) :=
  univ.filter fun r => f + (rotations r).1 < 4

private def inU (x : Rotation) : Label → Prop
  | .inl k => k + x.2.1 < 12
  | .inr _ => False

private def inV (x : Rotation) : Label → Prop
  | .inl k => k + x.2.1 = 12 ∧ x.2.2 ∈ ({3, 4} : Finset (Fin 5))
  | .inr b => x.2.2 ≠ (if b then 3 else 4)

private def uCol (l : Label) : Finset (Fin 935) :=
  univ.filter fun r => inU (rotations r) l

private def vCol (l : Label) : Finset (Fin 935) :=
  univ.filter fun r => inV (rotations r) l

private theorem lowCount (f : Fin 11) : (lowCol f).card = 340 := by
  let e := rotations.trans (Equiv.prodCongr (Equiv.addLeft f) (Equiv.refl _))
  unfold lowCol
  rw [countBy e (fun r => f + (rotations r).1 < 4) (Iio (4 : Fin 11) ×ˢ (univ : Finset (Fin 17 × Fin 5)))
    (by intro r; simp [e])]
  simp

private def rotateMid (k : Fin 17) : Fin 935 ≃ Rotation :=
  rotations.trans (Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (Equiv.addLeft k) (Equiv.refl _)))

private theorem uCount (k : Fin 17) : (uCol (.inl k)).card = 660 := by
  unfold uCol
  rw [countBy (rotateMid k) (fun r => inU (rotations r) (.inl k))
    ((univ : Finset (Fin 11)) ×ˢ Iio (12 : Fin 17) ×ˢ (univ : Finset (Fin 5)))
    (by intro r; simp [inU, rotateMid])]
  simp

private theorem vCount (k : Fin 17) : (vCol (.inl k)).card = 22 := by
  unfold vCol
  rw [countBy (rotateMid k) (fun r => inV (rotations r) (.inl k))
    ((univ : Finset (Fin 11)) ×ˢ ({12} : Finset (Fin 17)) ×ˢ ({3, 4} : Finset (Fin 5)))
    (by
      intro r
      simp only [mem_product, mem_univ, true_and, mem_singleton]
      rfl)]
  simp

private theorem vSpecial (b : Bool) : (vCol (.inr b)).card = 748 := by
  unfold vCol
  rw [countBy rotations (fun r => inV (rotations r) (.inr b))
    ((univ : Finset (Fin 11)) ×ˢ (univ : Finset (Fin 17)) ×ˢ
      (univ.erase (if b then 3 else 4 : Fin 5)))
    (by intro r; simp [inV])]
  simp [card_erase_of_mem]

private theorem special_iff {i j : Fin 5} (e : Fin 19 ≃ Label)
    (hi : e (outerIdx i) = .inr false) (hj : e (outerIdx j) = .inr true) (d : Fin 19) :
    i.val = d.val ∨ j.val = d.val ↔ e d = .inr false ∨ e d = .inr true := by
  rw [← hi, ← hj, e.injective.eq_iff, e.injective.eq_iff]
  simp [Fin.ext_iff, outerIdx, eq_comm]

private def scheduleOf (i j : Fin 5) (e : Fin 19 ≃ Label)
    (hi : e (outerIdx i) = .inr false) (hj : e (outerIdx j) = .inr true) :
    Schedule i j where
  low := lowCol
  u d := uCol (e d)
  v d := vCol (e d)
  low_count := lowCount
  u_count d := by
    rw [if_congr (special_iff e hi hj d) rfl rfl]
    cases e d with
    | inl k => simpa using uCount k
    | inr b =>
      have hEmpty : uCol (.inr b) = ∅ := by
        unfold uCol
        apply filter_eq_empty_iff.mpr
        intro r _
        exact fun hf => hf
      rw [hEmpty]
      cases b <;> simp
  v_count d := by
    rw [if_congr (special_iff e hi hj d) rfl rfl]
    cases e d with
    | inl k => simpa using vCount k
    | inr b => cases b <;> simp [vSpecial]

private def rowShift (e : Fin 19 ≃ Label) (x : Rotation) : Fin 19 ≃ Label :=
  e.trans (Equiv.sumCongr (Equiv.addRight x.2.1) (Equiv.refl _))

private def vLabels (t : Fin 5) : Finset Label :=
  (if t ∈ ({3, 4} : Finset (Fin 5)) then ({12} : Finset (Fin 17)) else ∅).disjSum
    (univ.filter fun b : Bool => t ≠ (if b then 3 else 4))

private theorem vLabels_card : ∀ t, (vLabels t).card = 2 := by decide

theorem schedule_exists (i j : Fin 5) (h : i ≠ j) :
    ∃ m : Schedule i j, ∀ r : Fin 935,
      (Finset.univ.filter fun f => r ∈ m.low f).card = 4 ∧
      (Finset.univ.filter fun d => r ∈ m.u d).card = 12 ∧
      (Finset.univ.filter fun d => r ∈ m.v d).card = 2 ∧
      Disjoint (Finset.univ.filter fun d => r ∈ m.u d)
        (Finset.univ.filter fun d => r ∈ m.v d) := by
  obtain ⟨e, hi, hj⟩ := relabel i j h
  refine ⟨scheduleOf i j e hi hj, fun r => ⟨?_, ?_, ?_, ?_⟩⟩
  · refine (countBy (Equiv.addRight (rotations r).1) _ (Iio (4 : Fin 11)) ?_).trans
      (by decide)
    intro f
    simp [scheduleOf, lowCol]
  · refine (countBy (rowShift e (rotations r)) _
      ((Iio (12 : Fin 17)).disjSum (∅ : Finset Bool)) ?_).trans ?_
    · intro d
      simp only [scheduleOf, uCol, mem_filter, mem_univ, true_and, rowShift, Equiv.trans_apply]
      cases e d <;> simp [inU]
    · decide
  · refine (countBy (rowShift e (rotations r)) _ (vLabels (rotations r).2.2) ?_).trans
      (vLabels_card _)
    intro d
    simp only [scheduleOf, vCol, mem_filter, mem_univ, true_and, rowShift, Equiv.trans_apply]
    cases e d with
    | inl k =>
      by_cases ht : (rotations r).2.2 ∈ ({3, 4} : Finset (Fin 5)) <;>
        simp only [vLabels, ht, ↓reduceIte, inV] <;> simp
    | inr b => simp [vLabels, inV]
  · apply disjoint_left.mpr
    intro d hu hv
    simp only [scheduleOf, uCol, vCol, mem_filter, mem_univ, true_and] at hu hv
    cases he : e d with
    | inl k =>
      rw [he] at hu hv
      exact (ne_of_lt (show k + (rotations r).2.1 < 12 from hu)) hv.1
    | inr b =>
      rw [he] at hu
      exact hu

end

end LaminarConsistency
