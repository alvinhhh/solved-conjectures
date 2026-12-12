import RankMultiDefs
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

noncomputable section
open Classical

namespace RankKernel

variable {F I J K R : Type*} [Field F] [Fintype (I → F)] [Fintype K]

/-- With no tail and a zero-dimensional inner syndrome space, each
outer coordinate has exactly one label. Transfer full rank by reindexing. -/
theorem multi_full_empty [IsEmpty I] [IsEmpty J]
    (P : (J → F) →ₗ[F] (I → F)) (Q : (K → F) →ₗ[F] (R → F))
    (h : affineSpan F {x : K → F | Q (fun j => (x j)⁻¹) = 0} = ⊤) :
    affineSpan F (multiCode P Q) = ⊤ := by
  let e : (K × (I → F)) ⊕ J → K := Sum.elim Prod.fst isEmptyElim
  let L : (K → F) →ₗ[F] (((K × (I → F)) ⊕ J) → F) :=
    { toFun := fun x i => x (e i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hs : Function.Surjective L.toAffineMap := by
    intro w
    refine ⟨fun k => w (.inl (k, 0)), ?_⟩
    funext i
    rcases i with ⟨k, z⟩ | j
    · rw [Subsingleton.elim z 0]
      rfl
    · exact isEmptyElim j
  apply top_unique
  rw [← L.toAffineMap.span_eq_top_of_surjective hs h]
  apply affineSpan_mono
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨?_, Subsingleton.elim _ _⟩
  have hu : multiSum (L.toAffineMap x) = fun j => (x j)⁻¹ := by
    funext k
    unfold multiSum
    rw [Fintype.sum_unique]
    rfl
  rw [hu]
  exact hx

end RankKernel
