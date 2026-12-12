import RankCore
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.FieldTheory.Finiteness

noncomputable section
open Classical

namespace RankKernel

/-- Pull a linear form back through arbitrary coordinate and symbol permutations. -/
private theorem pullback_check {F J : Type} [Field F] [Fintype J]
    (σ : Equiv.Perm J) (π : J → Equiv.Perm F) (φ : (J → F) →ₗ[F] F) :
    ∃ (s : Finset J) (f : J → Equiv.Perm F), ∀ x, check s f x = φ (relabel σ π x) := by
  let a : J → F := fun i => φ (Pi.single (σ i) 1)
  let s := Finset.univ.filter fun i => a i ≠ 0
  let f : J → Equiv.Perm F := fun i =>
    if hi : a i ≠ 0 then (π i).trans (Equiv.mulLeft₀ (a i) hi) else Equiv.refl F
  refine ⟨s, f, fun x => ?_⟩
  have hsum : (∑ i, Pi.single (σ i) (π i (x i))) = relabel σ π x := by
    have he := Equiv.sum_comp σ (fun j => (Pi.single j (relabel σ π x j) : J → F))
    rw [Finset.univ_sum_single] at he
    simpa [relabel] using he
  calc
    check s f x = ∑ i ∈ s, a i * π i (x i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hai : a i ≠ 0 := (Finset.mem_filter.mp hi).2
      dsimp only [f]
      rw [dite_eq_left hai]
      rfl
    _ = ∑ i, a i * π i (x i) := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hi
      have hai : a i = 0 := by simpa [s] using hi
      rw [hai, zero_mul]
    _ = φ (relabel σ π x) := by
      rw [← hsum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      have he : Pi.single (σ i) (π i (x i)) = π i (x i) • Pi.single (σ i) (1 : F) := by
        simp [← Pi.single_smul]
      rw [he, map_smul]
      exact mul_comm _ _

theorem switch_span {F J : Type} [Field F] [Fintype F] [Fintype J]
    (C : Set (J → F)) (hc : C.Nonempty)
    (h : ∀ (s : Finset J) (f : J → Equiv.Perm F) (c : F),
      (∀ x ∈ C, check s f x = c) → ∃ U : Submodule F (J → F), ∀ x, x ∈ U ↔ check s f x = c)
    (σ : Equiv.Perm J) (π : J → Equiv.Perm F) :
    Module.finrank F (affineSpan F C).direction ≤
      Module.finrank F (affineSpan F (relabel σ π '' C)).direction := by
  obtain ⟨b, hb⟩ := hc
  let A := affineSpan F C
  let B := affineSpan F (relabel σ π '' C)
  have hA : b ∈ A := subset_affineSpan F C hb
  have hB (x) (hx : x ∈ C) : relabel σ π x ∈ B := subset_affineSpan F _ ⟨x, hx, rfl⟩
  have hd (x) (hx : x ∈ A) : relabel σ π x - relabel σ π b ∈ B.direction := by
    by_contra hbad
    obtain ⟨φ, hne, hzero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hbad inferInstance
    obtain ⟨s, f, hf⟩ := pullback_check σ π φ
    have he (y) (hy : y ∈ C) : check s f y = φ (relabel σ π b) := by
      rw [hf, ← sub_eq_zero, ← map_sub, ← Submodule.mem_bot F, ← hzero]
      exact ⟨_, AffineSubspace.vsub_mem_direction (hB y hy) (hB b hb), rfl⟩
    obtain ⟨U, hU⟩ := h s f _ he
    have hle : A ≤ U.toAffineSubspace := affineSpan_le.mpr fun y hy => (hU y).mpr (he y hy)
    apply hne
    rw [map_sub, sub_eq_zero, ← hf]
    exact (hU x).mp (hle hx)
  let g : A.direction → B.direction := fun v =>
    ⟨_, hd (v.val + b) (AffineSubspace.vadd_mem_of_mem_direction v.property hA)⟩
  have hg : Function.Injective g := by
    intro v w hvw
    have he : relabel σ π (v.val + b) = relabel σ π (w.val + b) :=
      sub_left_inj.mp (congrArg Subtype.val hvw)
    apply Subtype.ext
    apply add_right_cancel (b := b)
    funext i
    apply (π i).injective
    simpa [relabel] using congrFun he (σ i)
  have hcard := Nat.card_le_card_of_injective g hg
  rw [Module.natCard_eq_pow_finrank (K := F) (V := A.direction),
    Module.natCard_eq_pow_finrank (K := F) (V := B.direction),
    Nat.card_eq_fintype_card] at hcard
  exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp hcard

end RankKernel
