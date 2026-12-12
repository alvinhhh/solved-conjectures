import RankCore
import Mathlib.Algebra.Module.Pi

noncomputable section
open Classical

namespace RankKernel

variable {F J : Type*}

/-- Every word differs from some member of the set in at most one coordinate. -/
def CoversOne (C : Set (J → F)) : Prop :=
  ∀ x : J → F, ∃ h ∈ C, ∀ i j, x i ≠ h i → x j ≠ h j → i = j

theorem Perfect.coversOne {C : Set (J → F)} (hp : Perfect C) : CoversOne C :=
  fun x => (hp x).exists

variable [Field F]

/-- A check constant on a covering set detects exactly its projection onto the support. -/
theorem check_eq_iff_agrees {C : Set (J → F)} (hp : CoversOne C)
    {s : Finset J} {f : J → Equiv.Perm F} {c : F}
    (hv : ∀ h ∈ C, check s f h = c) (x : J → F) :
    check s f x = c ↔ ∃ h ∈ C, ∀ i ∈ s, h i = x i := by
  constructor
  · intro hx
    obtain ⟨h, hh, hd⟩ := hp x
    refine ⟨h, hh, fun i hi => ?_⟩
    by_contra hne
    have e : check s f x - check s f h = f i (x i) - f i (h i) := by
      unfold check
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_eq_single_of_mem i hi
      intro j _ hji
      have he : x j = h j := by_contra fun hj => hji (hd j i hj (Ne.symm hne))
      rw [he, sub_self]
    rw [hx, hv h hh, sub_self] at e
    exact hne ((f i).injective (sub_eq_zero.mp e.symm)).symm
  · rintro ⟨h, hh, he⟩
    rw [← hv h hh]
    exact Finset.sum_congr rfl fun i hi => congrArg (f i) (he i hi).symm

/-- The fiber of a check constant on a linear covering code is a submodule. -/
theorem switch_closed_cover (H : Submodule F (J → F)) (hp : CoversOne (H : Set (J → F)))
    (s : Finset J) (f : J → Equiv.Perm F) (c : F) (hv : ∀ x ∈ H, check s f x = c) :
    ∃ U : Submodule F (J → F), ∀ x, x ∈ U ↔ check s f x = c := by
  refine ⟨{ carrier := {x | ∃ h ∈ H, ∀ i ∈ s, h i = x i}
            zero_mem' := ⟨0, H.zero_mem, fun _ _ => rfl⟩
            add_mem' := ?_
            smul_mem' := ?_ }, fun x => (check_eq_iff_agrees hp hv x).symm⟩
  · rintro x y ⟨h, hh, hx⟩ ⟨k, hk, hy⟩
    exact ⟨h + k, H.add_mem hh hk, fun i hi => congrArg₂ (· + ·) (hx i hi) (hy i hi)⟩
  · rintro a x ⟨h, hh, hx⟩
    exact ⟨a • h, H.smul_mem a hh, fun i hi => congrArg (a • ·) (hx i hi)⟩

theorem switch_closed {F J : Type} [Field F] [Fintype F] [Fintype J]
    (H : Submodule F (J → F)) (hp : Perfect (H : Set (J → F)))
    (hq : 2 < Fintype.card F) (hn : 2 ≤ Fintype.card J)
    (s : Finset J) (f : J → Equiv.Perm F) (hf : ∀ i, f i 0 = 0)
    (hv : ∀ x ∈ H, check s f x = 0) :
    ∃ U : Submodule F (J → F), ∀ x, x ∈ U ↔ check s f x = 0 := by
  -- Keep the original named arguments for callers.
  have _ := hq
  have _ := hn
  have _ := hf
  exact switch_closed_cover H hp.coversOne s f 0 hv

end RankKernel
