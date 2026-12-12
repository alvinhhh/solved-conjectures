import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.List.Basic

/-! Intrinsic factorization lengths in additive submonoids of the natural numbers.
For a gluing we use the convention G = yA + xB, with x ∈ A and y ∈ B. -/

namespace Gluing

def Atom (A : AddSubmonoid ℕ) (n : ℕ) : Prop :=
  0 < n ∧ n ∈ A ∧ ∀ u ∈ A, ∀ v ∈ A, n = u + v → u = 0 ∨ v = 0

def L (A : AddSubmonoid ℕ) (n : ℕ) : Set ℕ :=
  {l | ∃ w : List ℕ, (∀ t ∈ w, Atom A t) ∧ w.sum = n ∧ w.length = l}

def Gap (S : Set ℕ) (d : ℕ) : Prop :=
  ∃ a ∈ S, a + d ∈ S ∧ 0 < d ∧ ∀ t ∈ S, a < t → a+d ≤ t

def BoundedGaps (S : Set ℕ) (D : ℕ) : Prop :=
  ∀ d, Gap S d → d ≤ D

def plus (S T : Set ℕ) : Set ℕ :=
  {l | ∃ a ∈ S, ∃ b ∈ T, l = a + b}

def glue (A B : AddSubmonoid ℕ) (x y : ℕ) : AddSubmonoid ℕ where
  carrier := {n | ∃ u ∈ A, ∃ v ∈ B, n = y*u + x*v}
  zero_mem' := ⟨0, A.zero_mem, 0, B.zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨u, hu, v, hv, rfl⟩ ⟨s, hs, t, ht, rfl⟩
    exact ⟨u+s, A.add_mem hu hs, v+t, B.add_mem hv ht,
      by rw [Nat.mul_add, Nat.mul_add, Nat.add_add_add_comm]⟩

structure Valid (A B : AddSubmonoid ℕ) (x y : ℕ) : Prop where
  xp : 0 < x
  yp : 0 < y
  xm : x ∈ A
  ym : y ∈ B
  xn : ¬ Atom A x
  yn : ¬ Atom B y
  cop : Nat.Coprime x y

end Gluing
