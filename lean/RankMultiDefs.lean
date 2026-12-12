import RankInverseDefs

noncomputable section
open Classical

namespace RankKernel

variable {F I J K R : Type*} [Field F] [Fintype (I → F)] [Fintype K]

/-- Each outer syndrome column gets its own block of inverse letters. -/
def multiSum (w : ((K × (I → F)) ⊕ J) → F) : K → F :=
  fun j => ∑ z : I → F, (w (.inl (j, z)))⁻¹

def multiMoment (w : ((K × (I → F)) ⊕ J) → F) : I → F :=
  ∑ j : K, ∑ z : I → F, (w (.inl (j, z)))⁻¹ • z

/-- The outer syndrome tests the block sums. The inner syndrome fixes the
coset of the tail from the joint moment of all inverse letters. -/
def multiCode (P : (J → F) →ₗ[F] (I → F)) (Q : (K → F) →ₗ[F] (R → F)) :
    Set (((K × (I → F)) ⊕ J) → F) :=
  {w | Q (multiSum w) = 0 ∧
    P (fun j => w (.inr j)) = fun i => (multiMoment w i)⁻¹}

end RankKernel
