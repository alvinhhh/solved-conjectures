import RankCore
import Mathlib.LinearAlgebra.Pi

noncomputable section
open Classical

namespace RankKernel

variable {F I J : Type*} [Field F] [Fintype (I → F)]

/-- A syndrome map for which each coset is a perfect code. -/
def Syndromes (P : (J → F) →ₗ[F] (I → F)) : Prop :=
  ∀ (y : J → F) (z : I → F), ∃! c : J → F, P c = z ∧
    ∀ i j, y i ≠ c i → y j ≠ c j → i = j

def invSum (w : ((I → F) ⊕ J) → F) : F :=
  ∑ r : I → F, (w (.inl r))⁻¹

def moment (w : ((I → F) ⊕ J) → F) : I → F :=
  ∑ r : I → F, (w (.inl r))⁻¹ • r

/-- The left coordinates form a nonlinear parity check. The right coordinates
fill one whole coset, determined by the left block. -/
def inverseCode (P : (J → F) →ₗ[F] (I → F)) : Set (((I → F) ⊕ J) → F) :=
  {w | invSum w = 0 ∧ P (fun j => w (.inr j)) = fun i => (moment w i)⁻¹}

end RankKernel
