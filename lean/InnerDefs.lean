import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Data.Set.Finite.Basic

namespace InnerMatrix

/-- Separation by homomorphisms to arbitrary finite semigroups. -/
def IsRF (S : Type) [Semigroup S] : Prop :=
  ∀ x y : S, x ≠ y → ∃ (F : Type) (_ : Semigroup F) (_ : Finite F)
    (f : S →ₙ* F), f x ≠ f y

/-- Generation by nonempty words in a finite set. -/
def IsFG (S : Type) [Semigroup S] : Prop :=
  ∃ A : Set S, A.Finite ∧ Subsemigroup.closure A = ⊤

/-- Relations on S, with multiplication in application order. -/
structure Graph (S : Type) where
  rel : S → S → Prop

theorem Graph.ext {S : Type} {a b : Graph S} (h : a.rel = b.rel) : a = b := by
  cases a
  cases b
  exact congrArg Graph.mk h

instance graphMonoid {S : Type} : Monoid (Graph S) where
  one := ⟨Eq⟩
  mul a b := ⟨fun x z => ∃ y, a.rel x y ∧ b.rel y z⟩
  one_mul a := by
    apply Graph.ext
    funext x y
    exact propext (show (∃ z, x = z ∧ a.rel z y) ↔ a.rel x y by simp)
  mul_one a := by
    apply Graph.ext
    funext x y
    exact propext (show (∃ z, a.rel x z ∧ z = y) ↔ a.rel x y by simp)
  mul_assoc a b c := by
    apply Graph.ext
    funext x w
    apply propext
    constructor
    · rintro ⟨z, ⟨y, hxy, hyz⟩, hzw⟩
      exact ⟨y, hxy, z, hyz, hzw⟩
    · rintro ⟨y, hxy, z, hyz, hzw⟩
      exact ⟨z, ⟨y, hxy, hyz⟩, hzw⟩

/-- The two domain equations and the output in §3 of Araújo et al. -/
def phi {S : Type} [Monoid S] (g h : S) : Graph S :=
  ⟨fun x y => g * h * x = x ∧ x * (g * h) = x ∧ h * x * g = y⟩

/-- Definition 3.8 on a monoid, which already contains its identity. -/
def Inn (S : Type) [Monoid S] : Submonoid (Graph S) :=
  Submonoid.closure {r | ∃ g h : S, r = phi g h}

end InnerMatrix

#print axioms InnerMatrix.Graph.ext
#print axioms InnerMatrix.IsRF
#print axioms InnerMatrix.IsFG
#print axioms InnerMatrix.phi
#print axioms InnerMatrix.Inn
