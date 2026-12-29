import HallIndependent
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Prod

/-! Coordinates of a cyclic primary factor, read from the least significant
digit. The only facts about the group used below are captured by Chart. -/

namespace HallShift

open scoped Classical

variable {P Q I : Type} {n p : ℕ}

def Before (r : P → Fin n → Fin p) (i : Fin n) (x y : P) : Prop :=
  ∀ j, j < i → r x j = r y j

def Split (r : P → Fin n → Fin p) (i : Fin n) (x y : P) : Prop :=
  Before r i x y ∧ r x i ≠ r y i

structure Chart (P : Type) [AddCommGroup P] [Fintype P] (n p : ℕ) where
  read : P ≃ (Fin n → Fin p)
  same : ∀ i x y u v, Split read i x y → x - y = u - v → Split read i u v
  align : ∀ i x y u v, Split read i x y → Split read i u v →
    ∃ k : ℕ, k.Coprime (Fintype.card P) ∧ k • (x-y) = u-v

namespace Chart

variable [AddCommGroup P] [Fintype P] (d : Chart P n p) (a : I → P × Q)

def active (i : Fin n) : Prop := ∃ x y, Split d.read i (a x).1 (a y).1

abbrev Red := {i : Fin n // d.active a i}
abbrev Blue := {i : Fin n // ¬ d.active a i}
abbrev Input := d.Red a → Fin p
abbrev Address := d.Blue a → Fin p

def key (x : I) : d.Input a := fun i => d.read (a x).1 i.val
def addr (x : P) : d.Address a := fun i => d.read x i.val

theorem first {x y : P} (ne : x ≠ y) : ∃ i, Split d.read i x y := by
  let s := Finset.univ.filter fun j => d.read x j ≠ d.read y j
  have h : s.Nonempty := by
    by_contra! hh
    apply ne
    apply d.read.injective
    funext j
    by_contra hj
    have H : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
    simp [hh] at H
  refine ⟨s.min' h,?_,(Finset.mem_filter.mp (s.min'_mem h)).2⟩
  intro j hj
  by_contra he
  exact hj.not_ge (s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))

theorem key_injective (inj : Function.Injective (fun i => (a i).1)) :
    Function.Injective (d.key a) := by
  intro x y he
  apply inj
  by_contra hxy
  obtain ⟨i,hs⟩ := d.first hxy
  exact hs.2 (congrFun he ⟨i,⟨x,y,hs⟩⟩)

theorem capacity : Fintype.card (d.Input a) * Fintype.card (d.Address a) =
    Fintype.card P := by
  rw [← Fintype.card_prod]
  exact (Fintype.card_congr (d.read.trans
    (Equiv.piEquivPiSubtypeProd (d.active a) (fun _ => Fin p)))).symm

theorem key_split (onto : Function.Surjective (d.key a)) (i : d.Red a)
    (x : I) (v : Fin p) : ∃ y, Before d.read i.val (a x).1 (a y).1 ∧
      d.read (a y).1 i.val = v := by
  obtain ⟨y,hy⟩ := onto (fun j => if j.val = i.val then v else d.key a x j)
  refine ⟨y,?_,?_⟩
  · intro j hj
    by_contra he
    obtain ⟨k,hk⟩ := d.first (show (a x).1 ≠ (a y).1 from
      fun e => he (by rw [e]))
    have lt : k < i.val := (le_of_not_gt (fun h => he (hk.1 j h))).trans_lt hj
    have H := congrFun hy ⟨k,⟨x,y,hk⟩⟩
    exact hk.2 (by simpa [key,lt.ne] using H.symm)
  · simpa [key] using congrFun hy i

end Chart
end HallShift
