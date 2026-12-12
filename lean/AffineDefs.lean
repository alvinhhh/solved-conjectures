import Mathlib.Algebra.Module.Basic
import Mathlib.SetTheory.Cardinal.Basic

open Cardinal
universe u
namespace AffineTiles

variable (K : Type u) {E : Type u} [Field K] [AddCommGroup E] [Module K E]

def Packing (U V : Set E) : Prop :=
  Disjoint U V ∧
  ∀ a ∈ U, ∀ b ∈ V, ∀ c ∈ U, ∀ d ∈ V, ∀ s t : K,
    s • a + (1-s) • b = t • c + (1-t) • d →
    s = t ∧ (s ≠ 0 → a = c) ∧ (s ≠ 1 → b = d)

def Covers (U V : Set E) (x : E) : Prop :=
  ∃ a ∈ U, ∃ b ∈ V, ∃ t : K, x = t • a + (1-t) • b

def Avoid (A : Set E) (z : E) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ i j k : K,
    i + j + k = 1 → z ≠ i • a + j • b + k • c

def HasRoom (E : Type u) [AddCommGroup E] [Module K E] : Prop :=
  ∀ A : Set E, #A < #E → ∃ z : E, Avoid K A z

def CanExtend (E : Type u) [AddCommGroup E] [Module K E] : Prop :=
  ∀ U V : Set E, U.Nonempty → V.Nonempty → Packing K U V → #(U ∪ V : Set E) < #E →
    ∀ x : E, ¬ Covers K U V x →
    ∃ a b : E, a ∉ U ∧ b ∉ V ∧ Packing K (insert a U) (insert b V) ∧
      Covers K (insert a U) (insert b V) x

end AffineTiles
