import RankMultiDefs
import RankInverseFull

noncomputable section
open Classical

namespace RankKernel

variable {F I J K R : Type*} [Field F] [Fintype F]
  [Fintype I] [Fintype J] [Fintype K]

private def blockMap (k : K) :
    (((I → F) ⊕ J) → F) →ₗ[F] (((K × (I → F)) ⊕ J) → F) := by
  classical
  exact
    { toFun := fun w => Sum.elim (fun p => if p.1 = k then w (.inl p.2) else 0)
        (fun j => w (.inr j))
      map_add' := by
        intro u v
        funext t
        rcases t with ⟨l, z⟩ | j
        · by_cases h : l = k <;> simp [h]
        · rfl
      map_smul' := by
        intro a w
        funext t
        rcases t with ⟨l, z⟩ | j
        · by_cases h : l = k <;> simp [h]
        · rfl }

omit [Fintype J] in
private lemma block_mem (P : (J → F) →ₗ[F] (I → F))
    (Q : (K → F) →ₗ[F] (R → F)) (k : K)
    {w : ((I → F) ⊕ J) → F} (hw : w ∈ inverseCode P) :
    blockMap k w ∈ multiCode P Q := by
  classical
  have hleft (l : K) (z : I → F) :
      ((blockMap k w) (.inl (l, z)))⁻¹ =
        if l = k then (w (.inl z))⁻¹ else 0 := by
    by_cases h : l = k <;> simp [blockMap, h]
  have hsum : multiSum (blockMap k w) = 0 := by
    funext l
    simp only [multiSum, hleft]
    by_cases h : l = k
    · simpa [h, invSum] using hw.1
    · simp [h]
  have hmoment : multiMoment (blockMap k w) = moment w := by
    unfold multiMoment moment
    simp_rw [hleft, ite_smul, zero_smul]
    simp
  constructor
  · rw [hsum, map_zero]
  · change P (fun j => w (.inr j)) =
      fun i => (multiMoment (blockMap k w) i)⁻¹
    rw [hmoment]
    exact hw.2

theorem multi_full [Nonempty I] [Nonempty K]
    (P : (J → F) →ₗ[F] (I → F)) (Q : (K → F) →ₗ[F] (R → F))
    (hp : Syndromes P) (hq : 4 < Fintype.card F) :
    affineSpan F (multiCode P Q) = ⊤ := by
  classical
  have hzero : (0 : ((K × (I → F)) ⊕ J) → F) ∈ multiCode P Q := by
    have hs : multiSum (0 : ((K × (I → F)) ⊕ J) → F) = 0 := by
      funext k
      simp [multiSum]
    constructor
    · rw [hs, map_zero]
    · simp [multiMoment, ← Pi.zero_def]
  let D := (affineSpan F (multiCode P Q)).direction
  have hb := mem_affineSpan F hzero
  have hD : multiCode P Q ⊆ D := by
    intro w hw
    have h : w - 0 ∈ D :=
      AffineSubspace.vsub_mem_direction (mem_affineSpan F hw) hb
    simpa using h
  have hembed (k : K) (w : ((I → F) ⊕ J) → F) : blockMap k w ∈ D := by
    have hs : affineSpan F (inverseCode P) ≤
        (D.comap (blockMap k)).toAffineSubspace := by
      apply affineSpan_le.mpr
      intro v hv
      exact hD (block_mem P Q k hv)
    rw [inverse_full P hp hq] at hs
    exact hs (by trivial : w ∈ (⊤ : AffineSubspace F (((I → F) ⊕ J) → F)))
  apply (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨_, hb⟩).mp
  apply Submodule.eq_top_iff'.mpr
  intro w
  rw [← Finset.univ_sum_single w]
  apply D.sum_mem
  rintro (⟨k, z⟩ | j) _
  · have he : blockMap (I := I) (J := J) k (Pi.single (.inl z) (w (.inl (k, z)))) =
        Pi.single (.inl (k, z)) (w (.inl (k, z))) := by
      funext t
      rcases t with ⟨l, r⟩ | j
      · by_cases h : l = k
        · subst l
          simp [blockMap, Pi.single_apply]
        · simp [blockMap, Pi.single_apply, h]
      · simp [blockMap, Pi.single_apply]
    rw [← he]
    exact hembed k _
  · let k : K := Classical.arbitrary K
    have he : blockMap (I := I) (J := J) k (Pi.single (.inr j) (w (.inr j))) =
        Pi.single (.inr j) (w (.inr j)) := by
      funext t
      rcases t with ⟨l, r⟩ | s <;> simp [blockMap, Pi.single_apply]
    rw [← he]
    exact hembed k _

end RankKernel
