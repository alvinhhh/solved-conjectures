import RankMultiDefs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

noncomputable section
open Classical

namespace RankKernel

variable {F I J K R : Type} [Field F] [Fintype (I → F)] [Fintype K]

private def rawMoment (x : K × (I → F) → F) : I → F :=
  ∑ j : K, ∑ z : I → F, x (j, z) • z

private def rawSum (x : K × (I → F) → F) : K → F :=
  fun j => ∑ z : I → F, x (j, z)

/-- A pair in one block has zero block sums and realizes any moment. -/
private theorem raw_pair [Nonempty K] (z : I → F) :
    ∃ x : K × (I → F) → F, rawSum x = 0 ∧ rawMoment x = z := by
  obtain ⟨k⟩ := ‹Nonempty K›
  let x : K × (I → F) → F := fun p => if p.1 = k then
    (if p.2 = z then 1 else 0) - (if p.2 = 0 then 1 else 0) else 0
  refine ⟨x, ?_, ?_⟩
  · funext j
    by_cases hj : j = k <;> simp [rawSum, x, hj, Finset.sum_sub_distrib]
  · unfold rawMoment
    rw [Fintype.sum_eq_single k]
    · simp [x, sub_smul, ite_smul, Finset.sum_sub_distrib]
    · intro j hj
      simp [x, hj]

private theorem raw_tail_mem [Nonempty K] [Fintype F] (hq : 4 < Fintype.card F)
    (P : (J → F) →ₗ[F] (I → F)) (Q : (K → F) →ₗ[F] (R → F))
    (D : Submodule F (((K × (I → F)) ⊕ J) → F))
    (hD : ∀ x y, Q (rawSum x) = 0 → P y = (fun i => (rawMoment x i)⁻¹) →
      Sum.elim x y ∈ D) (y : J → F) : Sum.elim (0 : K × (I → F) → F) y ∈ D := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {-1, 0, (1 : F)}) (t := Finset.univ)
    (Finset.card_le_three.trans_lt (by simp; omega))
  have hne : a⁻¹ - a ≠ 0 := sub_ne_zero.mpr (by
    rw [Ne, inv_eq_self₀]
    simpa using ha)
  obtain ⟨x, hs, hm⟩ := raw_pair (K := K) (fun i => (P y i)⁻¹)
  have hw := hD x y (by rw [hs, map_zero]) (by simp [hm])
  have hv := hD (a • x) (a⁻¹ • y) (by
    have he : rawSum (a • x) = a • rawSum x := by
      funext j
      simp [rawSum, Finset.mul_sum]
    rw [he, hs, smul_zero, map_zero]) (by
    have he : rawMoment (a • x) = a • rawMoment x := by
      simp [rawMoment, Finset.smul_sum, mul_smul]
    rw [he, hm, map_smul]
    funext i
    simp [mul_inv_rev, mul_comm])
  apply (D.smul_mem_iff hne).mp
  have h : Sum.elim (a • x) (a⁻¹ • y) - a • Sum.elim x y =
      (a⁻¹ - a) • (Sum.elim (0 : K × (I → F) → F) y) := by
    funext i
    cases i <;> simp [sub_mul]
  rw [← h]
  exact D.sub_mem hv (D.smul_mem a hw)

/-- Inverting only the active letters produces exactly the outer rank defect. -/
theorem multi_drop_exact [Fintype F] [Nonempty K] [Fintype J] [Fintype R]
    (P : (J → F) →ₗ[F] (I → F)) (Q : (K → F) →ₗ[F] (R → F))
    (hP : Syndromes P) (hQ : Syndromes Q) (hq : 4 < Fintype.card F) :
    ∃ (σ : Equiv.Perm ((K × (I → F)) ⊕ J))
      (π : ((K × (I → F)) ⊕ J) → Equiv.Perm F),
      Module.finrank F (affineSpan F (relabel σ π '' multiCode P Q)).direction +
        Fintype.card R = Fintype.card ((K × (I → F)) ⊕ J) := by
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
  let C := relabel (Equiv.refl _) π '' multiCode P Q
  let D := (affineSpan F C).direction
  have hzero : (0 : ((K × (I → F)) ⊕ J) → F) ∈ C := by
    refine ⟨0, ?_, ?_⟩
    · have hz : multiSum (0 : ((K × (I → F)) ⊕ J) → F) = 0 := by
        funext k
        simp [multiSum]
      simp [multiCode, hz, multiMoment, ← Pi.zero_def]
    · funext i
      cases i <;> simp [relabel, π]
  have hD : ∀ x y, Q (rawSum x) = 0 → P y = (fun i => (rawMoment x i)⁻¹) →
      Sum.elim x y ∈ D := by
    intro x y hs hm
    have hw : Sum.elim x y ∈ C := by
      refine ⟨Sum.elim (fun p => (x p)⁻¹) y, ⟨?_, ?_⟩, ?_⟩
      · have he : multiSum (Sum.elim (fun p => (x p)⁻¹) y) = rawSum x := by
          funext k
          simp [multiSum, rawSum]
        rw [he]
        exact hs
      · simpa [multiMoment, rawMoment] using hm
      · funext i
        cases i <;> simp [relabel, π]
    have h : Sum.elim x y - (0 : ((K × (I → F)) ⊕ J) → F) ∈ D :=
      AffineSubspace.vsub_mem_direction (mem_affineSpan F hw) (mem_affineSpan F hzero)
    simpa using h
  have heq : D = LinearMap.ker L := by
    refine le_antisymm hd ?_
    intro w hw
    let x := fun p => w (.inl p)
    obtain ⟨y, hy, _⟩ := hP 0 (fun i => (rawMoment x i)⁻¹)
    have h := D.add_mem (hD x y hw hy.1)
      (raw_tail_mem hq P Q D hD ((fun j => w (.inr j)) - y))
    have he : Sum.elim x y + Sum.elim (0 : K × (I → F) → F) ((fun j => w (.inr j)) - y) = w := by
      funext i
      cases i <;> simp [x]
    rwa [he] at h
  have hn := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hLsurj, finrank_top, Module.finrank_pi,
    Module.finrank_pi, ← heq, add_comm] at hn
  exact hn

end RankKernel
