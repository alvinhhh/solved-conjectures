import Mathlib.Data.List.Count
import Mathlib.Basic.Finite.Sum
import Mathlib.SetTheory.Cardinal.Finite

/-! Progressive walks on the whole integer line. The history is in reverse
chronological order. A continuation lists its destinations in forward order. -/

namespace DirectedAnimals.Walk

open List
open scoped Classical

abbrev History := List ℤ

/-- Test a destination against all earlier visits, including the initial zero. -/
def allowed (p : History) (y : ℤ) : Prop :=
  y ∈ p ∨ y = 0 ∨ y = 1 ∨ 2 ≤ p.count (y-1) ∨ 2 ≤ p.count (y+1)

def adjacent (x y : ℤ) : Prop := y = x-1 ∨ y = x+1

def legal (p : History) : List ℤ → Prop
  | [] => True
  | y :: w => adjacent (p.headD 0) y ∧ allowed p y ∧ legal (y::p) w

def covers (p : History) (l : ℤ) (r : ℕ) : Prop :=
  ∀ i, i ∈ p ↔ l ≤ i ∧ i ≤ l+r

abbrev Test := ℤ → ℕ → ℤ → Prop

def ends (φ : Test) (p : History) : Prop :=
  ∃ l r, covers p l r ∧ φ l r (p.headD 0)

abbrev Tail (φ : Test) (p : History) (n : ℕ) :=
  {w : List ℤ // w.length = n ∧ legal p w ∧ ends φ (w.reverse ++ p)}

/-- Prescribe the span, the distance from zero to the minimum and the final offset. -/
def sites (r i h : ℕ) : Test := fun l j x => j = r ∧ l = -(i:ℤ) ∧ x = l+h

abbrev Branch (φ : Test) (p : History) (n : ℕ) (y : ℤ) :=
  {_w : Tail φ (y::p) n // allowed p y}

abbrev Fork (φ : Test) (p : History) (n : ℕ) :=
  Branch φ p n (p.headD 0 - 1) ⊕ Branch φ p n (p.headD 0 + 1)

variable {φ : Test} {p : History} {n : ℕ} {y : ℤ}

def prepend (a : adjacent (p.headD 0) y) (b : Branch φ p n y) : Tail φ p (n+1) :=
  ⟨y::b.val.val, by simp [b.val.property.1],
    ⟨a,b.property,b.val.property.2.1⟩, by simpa using b.val.property.2.2⟩

def join : Fork φ p n → Tail φ p (n+1)
  | .inl b => prepend (.inl rfl) b
  | .inr b => prepend (.inr rfl) b

theorem join_bijective : Function.Bijective (join (φ := φ) (p := p) (n := n)) := by
  constructor
  · rintro (a|a) (b|b) h
    · have g := congrArg Subtype.val h
      change (_ : ℤ)::a.val.val = _::b.val.val at g
      exact congrArg Sum.inl (Subtype.ext (Subtype.ext (cons.inj g).2))
    · have g := congrArg Subtype.val h
      have e : p.headD 0 - 1 = p.headD 0 + 1 := (cons.inj g).1
      omega
    · have g := congrArg Subtype.val h
      have e : p.headD 0 + 1 = p.headD 0 - 1 := (cons.inj g).1
      omega
    · have g := congrArg Subtype.val h
      change (_ : ℤ)::a.val.val = _::b.val.val at g
      exact congrArg Sum.inr (Subtype.ext (Subtype.ext (cons.inj g).2))
  · rintro ⟨(_|⟨i,w⟩),hw,leg,endw⟩
    · simp at hw
    · have len : w.length = n := Nat.succ.inj hw
      simp only [reverse_cons,append_assoc,singleton_append] at endw
      obtain ⟨a,b,c⟩ := leg
      rcases a with rfl|rfl
      · exact ⟨.inl ⟨⟨w,len,c,endw⟩,b⟩,rfl⟩
      · exact ⟨.inr ⟨⟨w,len,c,endw⟩,b⟩,rfl⟩

instance zero_unique : Subsingleton (Tail φ p 0) :=
  ⟨fun a b => Subtype.ext ((length_eq_zero_iff.mp a.property.1).trans
    (length_eq_zero_iff.mp b.property.1).symm)⟩

instance finite_tail (φ : Test) (p : History) (n : ℕ) : Finite (Tail φ p n) := by
  induction n generalizing p with
  | zero => infer_instance
  | succ n ih =>
    let : Finite (Tail φ ((p.headD 0-1)::p) n) := ih _
    let : Finite (Tail φ ((p.headD 0+1)::p) n) := ih _
    let : Finite (Fork φ p n) := by unfold Fork Branch; infer_instance
    exact Finite.of_surjective join join_bijective.surjective

end DirectedAnimals.Walk
