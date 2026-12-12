import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

noncomputable section
open Classical

namespace RankKernel

variable {F J : Type*} [Field F] [Fintype J]

def Perfect (C : Set (J → F)) : Prop :=
  ∀ x : J → F, ∃! c : J → F, c ∈ C ∧ ∀ i j, x i ≠ c i → x j ≠ c j → i = j

def Conic (C : Set (J → F)) : Prop :=
  ∀ c ∈ C, ∀ a : F, a • c ∈ C

def Shift (C : Set (J → F)) (h : J → F) : Prop :=
  ∀ c ∈ C, ∀ a : F, c + a • h ∈ C

def check (s : Finset J) (f : J → Equiv.Perm F) (x : J → F) : F :=
  ∑ i ∈ s, f i (x i)

def relabel (σ : Equiv.Perm J) (π : J → Equiv.Perm F) (w : J → F) : J → F :=
  fun k => π (σ.symm k) (w (σ.symm k))

end RankKernel
