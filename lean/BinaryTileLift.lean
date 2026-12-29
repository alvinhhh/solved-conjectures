import BinaryTileCharacter
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin

/-! Doubling a set by a disjoint translate and lifting a subspace
complement. In an elementary abelian 2-group closure under addition
and membership of zero suffice for a subspace. -/

namespace BinaryTile

variable {V W I : Type} [AddCommGroup V]

def LinearTile (a : I → V) : Prop :=
  ∃ H : Set V, 0 ∈ H ∧ (∀ x ∈ H, ∀ y ∈ H, x+y ∈ H) ∧
    ∀ x : V, ∃! i, x+a i ∈ H

def layer (a : I → V) (v : V) : I ⊕ I → V := Sum.elim a (fun i => a i + v)

def enlarge (H : Set V) (v : V) : Set V := {z | z ∈ H ∨ z+v ∈ H}

variable {a : I → V} {v : V} {H : Set V}

theorem enlarge_add (vv : v + v = 0) (cl : ∀ x ∈ H, ∀ y ∈ H, x+y ∈ H) :
    ∀ x ∈ enlarge H v, ∀ y ∈ enlarge H v, x+y ∈ enlarge H v := by
  rintro x (hx|hx) y (hy|hy)
  · exact Or.inl (cl _ hx _ hy)
  · right
    rw [add_assoc]
    exact cl _ hx _ hy
  · right
    rw [add_right_comm]
    exact cl _ hx _ hy
  · left
    have e := cl _ hx _ hy
    rw [add_add_add_comm,vv,add_zero] at e
    exact e

theorem lift_layer (vv : v + v = 0) (h : LinearTile (layer a v)) : LinearTile a := by
  obtain ⟨H,z,cl,h⟩ := h
  refine ⟨enlarge H v,Or.inl z,enlarge_add vv cl,fun x => ?_⟩
  obtain ⟨j,hj,unique⟩ := h x
  let forget : I ⊕ I → I := Sum.elim id id
  refine ⟨forget j,?_,?_⟩
  · cases j with
    | inl i => exact Or.inl hj
    | inr i =>
      right
      rw [add_assoc]
      exact hj
  · rintro i (hi|hi)
    · exact congrArg forget (unique (.inl i) hi)
    · rw [add_assoc] at hi
      exact congrArg forget (unique (.inr i) hi)

variable [Fintype V] [Fintype W] [Zero W] [DecidableEq V] [Fintype I] {P : Table V W}

include P in
theorem full_tile (ha : Function.Injective a) (sz : Fintype.card I = Fintype.card V) :
    LinearTile a := by
  have hs := ((Fintype.bijective_iff_injective_and_card a).mpr ⟨ha,sz⟩).2
  refine ⟨{0},rfl,?_,?_⟩
  · rintro x (rfl : x = 0) y (rfl : y = 0)
    exact zero_add _
  · intro x
    obtain ⟨i,h⟩ := hs x
    exact ⟨i,(P.sum_zero _ _).mpr h,fun j hj =>
      ha (((P.sum_zero _ _).mp hj).trans h.symm)⟩


end BinaryTile
