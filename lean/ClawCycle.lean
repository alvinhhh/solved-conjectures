import ClawBound
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Order.Fin.Basic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section
namespace ClawStars
open Finset
open scoped Classical

namespace Cycle

/-- The s-th power of the cyclic order of (m+1)(s+1) elements,
    written using rows and columns. -/
abbrev Vertex (m s : ℕ) := Fin (m+1) × Fin (s+1)
variable {m s : ℕ} {x y z : Vertex m s}

def before (x y : Vertex m s) : Prop :=
  (y.1 = x.1 ∧ y.2 < x.2) ∨ (finRotate _ y.1 = x.1 ∧ x.2 < y.2)

def graph (m s : ℕ) : Graph (Vertex m s) where
  N x := univ.filter fun y ↦ before x y ∨ before y x
  loop := by
    intro x
    simp [before]
  symm := by
    intro v w hw
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2.symm⟩

theorem adjacent : y ∈ (graph m s).N x ↔ before x y ∨ before y x := by
  simp only [graph,mem_filter,mem_univ,true_and]

theorem col_ne (h : y ∈ (graph m s).N x) : x.2 ≠ y.2 := by
  rcases adjacent.mp h with (⟨_,a⟩|⟨_,a⟩)|(⟨_,a⟩|⟨_,a⟩)
  · exact a.ne'
  · exact a.ne
  · exact a.ne
  exact a.ne'

theorem same (e : y.1 = x.1) (ne : x ≠ y) : y ∈ (graph m s).N x := by
  rcases lt_trichotomy y.2 x.2 with a|a|a
  · exact adjacent.mpr (Or.inl (Or.inl ⟨e,a⟩))
  · exact (ne (Prod.ext e.symm a.symm)).elim
  exact adjacent.mpr (Or.inr (Or.inl ⟨e.symm,a⟩))

theorem left_clique (a : before x y) (b : before x z) (ne : y ≠ z) :
    z ∈ (graph m s).N y := by
  rcases a with ⟨h,i⟩|⟨h,i⟩ <;> rcases b with ⟨j,k⟩|⟨j,k⟩
  · exact same (j.trans h.symm) ne
  · exact adjacent.mpr (Or.inl (Or.inr ⟨j.trans h.symm,i.trans k⟩))
  · exact adjacent.mpr (Or.inr (Or.inr ⟨h.trans j.symm,k.trans i⟩))
  exact same ((finRotate _).injective (j.trans h.symm)) ne

theorem right_clique (a : before y x) (b : before z x) (ne : y ≠ z) :
    z ∈ (graph m s).N y := by
  rcases a with ⟨h,i⟩|⟨h,i⟩ <;> rcases b with ⟨j,k⟩|⟨j,k⟩
  · exact same (j.symm.trans h) ne
  · exact adjacent.mpr (Or.inr (Or.inr ⟨by rw [← h,j],k.trans i⟩))
  · exact adjacent.mpr (Or.inl (Or.inr ⟨by rw [← j,h],i.trans k⟩))
  exact same (j.symm.trans h) ne

def past (x : Vertex m s) : Finset (Vertex m s) := univ.filter (before x)
def future (x : Vertex m s) : Finset (Vertex m s) := univ.filter fun y ↦ before y x

def Clique (C : Finset (Vertex m s)) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, u ≠ v → v ∈ (graph m s).N u

theorem past_clique (x : Vertex m s) : Clique (past x) :=
  fun _ a _ b ↦ left_clique (mem_filter.mp a).2 (mem_filter.mp b).2

theorem future_clique (x : Vertex m s) : Clique (future x) :=
  fun _ a _ b ↦ right_clique (mem_filter.mp a).2 (mem_filter.mp b).2

theorem covered (x : Vertex m s) : (graph m s).N x = past x ∪ future x := by
  ext y
  simp only [adjacent,past,future,mem_union,mem_filter,mem_univ,true_and]

theorem Clique.small {C : Finset (Vertex m s)} (h : Clique C)
    (sub : C ⊆ (graph m s).N x) : #C ≤ s := by
  have inj : Set.InjOn (Prod.snd : Vertex m s → Fin (s+1)) ↑C := by
    intro a ha b hb e
    by_contra ne
    exact col_ne (h a ha b hb ne) e
  have sub' : C.image Prod.snd ⊆ univ.erase x.2 := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    exact mem_erase.mpr ⟨(col_ne (sub hy)).symm,mem_univ _⟩
  have bound := card_le_card sub'
  rw [card_image_of_injOn inj,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at bound
  exact bound

theorem bounded (m s : ℕ) : (graph m s).Bounded (2*s) := by
  intro x
  have a := (past_clique x).small (x := x) (by rw [covered]; exact subset_union_left)
  have b := (future_clique x).small (x := x) (by rw [covered]; exact subset_union_right)
  rw [covered]
  exact (card_union_le _ _).trans (by omega)

theorem Clique.at_most_one {C D : Finset (Vertex m s)} (h : Clique C)
    (j : (graph m s).Independent D) : #(C ∩ D) ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨ac,ad⟩ := mem_inter.mp ha
  obtain ⟨bc,bd⟩ := mem_inter.mp hb
  by_contra ne
  exact j _ ad _ bd (h _ ac _ bc ne)

theorem claw_free (m s : ℕ) : (graph m s).ClawFree := by
  intro v D sub size ind
  have h : D ⊆ (past v ∩ D) ∪ (future v ∩ D) := by
    intro i hi
    have e := sub hi
    rw [covered] at e
    rcases mem_union.mp e with p|p
    · exact mem_union_left _ (mem_inter.mpr ⟨p,hi⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨p,hi⟩)
  have b := (card_le_card h).trans (card_union_le _ _)
  have a := (past_clique v).at_most_one ind
  have c := (future_clique v).at_most_one ind
  omega

end Cycle

end ClawStars
end
