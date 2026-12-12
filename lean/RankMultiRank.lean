import RankMultiDefs
import RankDimension

noncomputable section
open Classical

namespace RankKernel

variable {F I J K R : Type} [Field F] [Fintype (I → F)] [Fintype K]

omit [Fintype K] in
private theorem multiSum_smul (a : F) (w : ((K × (I → F)) ⊕ J) → F) :
    multiSum (a • w) = a⁻¹ • multiSum w := by
  funext k
  simp [multiSum, Pi.smul_apply, smul_eq_mul, mul_inv_rev, Finset.mul_sum, mul_comm]

private theorem multiMoment_smul (a : F) (w : ((K × (I → F)) ⊕ J) → F) :
    multiMoment (a • w) = a⁻¹ • multiMoment w := by
  simp [multiMoment, Pi.smul_apply, smul_eq_mul, mul_inv_rev, mul_comm,
    mul_smul, Finset.smul_sum]

/-- Both inverse checks are preserved by scalar multiplication, including zero. -/
theorem multi_conic (P : (J → F) →ₗ[F] (I → F))
    (Q : (K → F) →ₗ[F] (R → F)) : Conic (multiCode P Q) := by
  intro w hw a
  rcases hw with ⟨hs, hm⟩
  constructor
  · rw [multiSum_smul, map_smul, hs, smul_zero]
  · change P (a • (fun j => w (.inr j))) = _
    rw [map_smul, hm, multiMoment_smul]
    ext i
    simp [Pi.smul_apply, smul_eq_mul, mul_inv_rev, mul_comm]

private def multiRightWord (h : J → F) : ((K × (I → F)) ⊕ J) → F :=
  Sum.elim (fun _ => 0) h

private theorem multiRightWord_mem_kernel (P : (J → F) →ₗ[F] (I → F))
    (Q : (K → F) →ₗ[F] (R → F)) (h : LinearMap.ker P) :
    multiRightWord h.val ∈ translationKernel (multiCode P Q) := by
  intro w hw a
  rcases hw with ⟨hs, hm⟩
  have hsum : multiSum (w + a • multiRightWord h.val) = multiSum w := by
    funext k
    simp [multiSum, multiRightWord]
  have hmom : multiMoment (w + a • multiRightWord h.val) = multiMoment w := by
    simp [multiMoment, multiRightWord]
  constructor
  · rw [hsum, hs]
  · change P ((fun j => w (.inr j)) + a • h.val) = _
    rw [map_add, map_smul, LinearMap.mem_ker.mp h.property, smul_zero, add_zero,
      hm, hmom]

/-- The right-supported copy of the inner kernel gives the dimension bound. -/
theorem multi_kernel_lower [Fintype I] [Fintype J]
    (P : (J → F) →ₗ[F] (I → F)) (Q : (K → F) →ₗ[F] (R → F)) :
    Fintype.card J ≤ Module.finrank F (translationKernel (multiCode P Q)) +
      Fintype.card I := by
  let E : LinearMap.ker P →ₗ[F] translationKernel (multiCode P Q) :=
    { toFun := fun h => ⟨multiRightWord h.val, multiRightWord_mem_kernel P Q h⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        funext k
        cases k <;> simp [multiRightWord]
      map_smul' := by
        intro a x
        apply Subtype.ext
        funext k
        cases k <;> simp [multiRightWord] }
  have hE : Function.Injective E := by
    intro x y hxy
    apply Subtype.ext
    funext j
    exact congrFun (congrArg Subtype.val hxy) (.inr j)
  have hk := LinearMap.finrank_le_finrank_of_injective hE
  have hn := P.finrank_range_add_finrank_ker
  have hr := (LinearMap.range P).finrank_le
  rw [Module.finrank_pi] at hn hr
  omega

/-- Inverting the active symbols places the code in a kernel of codimension `card R`. -/
theorem multi_drop [Fintype J] [Fintype R]
    (P : (J → F) →ₗ[F] (I → F)) (Q : (K → F) →ₗ[F] (R → F))
    (hQ : Syndromes Q) :
    ∃ (σ : Equiv.Perm ((K × (I → F)) ⊕ J))
      (π : ((K × (I → F)) ⊕ J) → Equiv.Perm F),
      Module.finrank F (affineSpan F (relabel σ π '' multiCode P Q)).direction +
        Fintype.card R ≤ Fintype.card ((K × (I → F)) ⊕ J) := by
  let π : ((K × (I → F)) ⊕ J) → Equiv.Perm F :=
    Sum.elim (fun _ => Equiv.inv F) (fun _ => Equiv.refl F)
  let S : ((((K × (I → F)) ⊕ J) → F)) →ₗ[F] (K → F) :=
    { toFun := fun w k => ∑ z : I → F, w (.inl (k, z))
      map_add' := by
        intro x y
        ext k
        simp [Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        ext k
        simp [Finset.mul_sum] }
  let L := Q.comp S
  have hQsurj : Function.Surjective Q := by
    intro v
    obtain ⟨c, hc, _⟩ := hQ 0 v
    exact ⟨c, hc.1⟩
  have hSsurj : Function.Surjective S := by
    intro v
    let w : ((K × (I → F)) ⊕ J) → F :=
      Sum.elim (fun p => if p.2 = 0 then v p.1 else 0) (fun _ => 0)
    refine ⟨w, ?_⟩
    ext k
    simp [S, w]
  have hLsurj : Function.Surjective L := hQsurj.comp hSsurj
  refine ⟨Equiv.refl _, π, ?_⟩
  have hspan : affineSpan F (relabel (Equiv.refl _) π '' multiCode P Q) ≤
      (LinearMap.ker L).toAffineSubspace := by
    apply affineSpan_le_of_subset_coe
    rintro _ ⟨w, hw, rfl⟩
    change Q (multiSum w) = 0
    exact hw.1
  have hd := AffineSubspace.direction_le hspan
  rw [Submodule.toAffineSubspace_direction] at hd
  have hk := Submodule.finrank_mono hd
  have hn := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hLsurj, finrank_top, Module.finrank_pi,
    Module.finrank_pi] at hn
  omega

end RankKernel
