import CayleyCaps
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Fin

/-!
Split the positions into two halves and each half into sixteen slots.
The smaller coordinate on a diagonal ranges from zero to its cap.
-/

set_option autoImplicit false
namespace CayleyAvoid
open Finset
abbrev Slot := Bool × Fin 16
abbrev Pair := Slot × Slot
abbrev Tag := Bool × Fin 31
abbrev Limit := Tag → ℕ
abbrev Same := Bool × Fin 16 × Fin 16

def slot (u : Slot) : ℕ := (if u.1 then 16 else 0) + u.2.val
def Split (p : Pair) : Prop := p.1.1 ≠ p.2.1
def left (p : Pair) : Fin 16 := if p.1.1 then p.2.2 else p.1.2
def right (p : Pair) : Fin 16 := if p.1.1 then p.1.2 else p.2.2
def diagonal (p : Pair) : Fin 31 := ⟨(left p).val + 15 - (right p).val, by omega⟩
def offset (p : Pair) := min (left p).val (right p).val
def limit (t : Tag) : ℕ := min t.2.val (30 - t.2.val)
def Increasing (p q : Pair) : Prop := left p < left q ∧ right p < right q
def Good {r : ℕ} (a : Fin r → Pair) : Prop :=
  ∀ i j k, i < j → j < k → Split (a i) → Split (a j) → Split (a k) →
    Increasing (a i) (a j) → ¬ Increasing (a j) (a k)

def together (z : Same) : Pair := ((z.1,z.2.1),(z.1,z.2.2))
def clipped (x : ℕ) : Fin 16 := ⟨min x 15, by omega⟩
def separated (b : Bool) (t : Tag) (x : ℕ) : Pair :=
  let l : Slot := (false,clipped (x + (t.2.val - 15)))
  let r : Slot := (true,clipped (x + (15 - t.2.val)))
  if b then (r,l) else (l,r)

theorem plain_code (p : Pair) (h : ¬ Split p) :
    ∃ z : Same, together z = p := by
  obtain ⟨⟨b,x⟩,c,y⟩ := p
  have e : b = c := of_not_not h
  subst c
  exact ⟨(b,x,y),rfl⟩

theorem split_code (p : Pair) (h : Split p) (b : Bool) :
    separated p.1.1 (b,diagonal p) (offset p) = p := by
  obtain ⟨⟨c,x⟩,d,y⟩ := p
  cases c <;> cases d <;> simp [Split] at h
  all_goals
    simp [separated, clipped, diagonal, left, right, offset, Fin.ext_iff]
    omega

theorem offset_le (p : Pair) (b : Bool) : offset p ≤ limit (b,diagonal p) := by
  simp only [offset,limit,diagonal]
  omega

theorem diagonal_inc {p q : Pair} (he : diagonal p = diagonal q)
    (h : offset p < offset q) : Increasing p q := by
  have he' := congrArg Fin.val he
  simp only [diagonal] at he'
  unfold offset at h
  unfold Increasing
  omega

theorem split_order {p : Pair} (hp : Split p) :
    (slot p.1 = (left p).val ∧ slot p.2 = 16 + (right p).val) ∨
    (slot p.2 = (left p).val ∧ slot p.1 = 16 + (right p).val) := by
  obtain ⟨⟨b,x⟩,c,y⟩ := p
  cases b <;> cases c <;> simp [Split] at hp
  all_goals simp [slot,left,right]

end CayleyAvoid
