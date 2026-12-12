import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Pi

/-!
# Two spanning blocks and full affine rank

For a code defined by membership of its syndrome in a generating set containing zero,
two disjoint spanning blocks of columns rule out every nonzero normalized check.
Apply this to a quotient by the direction of the affine span after relabelling.
-/

noncomputable section
open Classical

namespace KrotovTwo

variable {F S J G : Type*} [Field F] [AddCommGroup S] [Module F S]
    [Fintype J] [AddCommGroup G]

/-- The blocks may leave some labels unused. -/
def TwoBlocks (F : Type*) [Field F] [Module F S] (M : J → S) : Prop :=
  ∃ A B : Set J, Disjoint A B ∧ Submodule.span F (M '' A) = ⊤ ∧
    Submodule.span F (M '' B) = ⊤

def syn (M : J → S) : (J → F) →ₗ[F] S where
  toFun w := ∑ j, w j • M j
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a w := by simp [Finset.smul_sum, smul_smul]

def code (M : J → S) (V : Set S) : Set (J → F) := {w | syn M w ∈ V}

def total (f : J → F → G) (w : J → F) := ∑ j, f j (w j)

/-- No additivity is assumed of the functions on symbols. -/
structure Check (M : J → S) (V : Set S) (f : J → F → G) : Prop where
  norm : ∀ j, f j 0 = 0
  van : ∀ w ∈ code M V, total f w = 0

def relabel (σ : Equiv.Perm J) (π : J → Equiv.Perm F) (w : J → F) : J → F :=
  fun k => π (σ.symm k) (w (σ.symm k))

variable {M : J → S} {V : Set S} {f : J → F → G}

theorem generates (hspan : Submodule.span F V = ⊤)
    (hsmul : ∀ (a : F) (x : S), x ∈ V → a • x ∈ V) :
    AddSubgroup.closure V = ⊤ := by
  apply top_unique
  intro x htop
  clear htop
  have hx : x ∈ Submodule.span F V := by rw [hspan]; trivial
  induction hx using Submodule.closure_induction with
  | zero => exact zero_mem _
  | add _ _ _ _ ha hb => exact add_mem ha hb
  | smul_mem a y hy => exact AddSubgroup.subset_closure (hsmul a y hy)

/-- Realize any syndrome on a prescribed spanning block. -/
private lemma lift_block {A : Set J} (hA : Submodule.span F (M '' A) = ⊤) (x : S) :
    ∃ u : J → F, (∀ j ∉ A, u j = 0) ∧ syn M u = x := by
  have hx : x ∈ Submodule.span F (M '' A) := by rw [hA]; trivial
  induction hx using Submodule.closure_induction with
  | zero => exact ⟨0, fun _ _ => rfl, map_zero _⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := hb
    exact ⟨u + v, fun j hj => by simp [hu j hj, hv j hj], map_add _ _ _⟩
  | smul_mem a y hy =>
    obtain ⟨j, hj, rfl⟩ := hy
    refine ⟨Pi.single j a, fun k hk => Pi.single_eq_of_ne (show k ≠ j by
      rintro rfl
      contradiction) _, ?_⟩
    simp [syn, Pi.single_apply, ite_smul]

private lemma Check.plus (hf : Check M V f) {B : Set J} {u v : J → F}
    (hu : ∀ j ∈ B, u j = 0) (hv : ∀ j ∉ B, v j = 0) :
    total f (u + v) = total f u + total f v := by
  unfold total
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ B
  · simp [hu j hj, hf.norm]
  · simp [hv j hj, hf.norm]

/-- A common completion on B compares two words supported outside B. The comparison
extends from differences in V to its additive closure by inserting a word on A. -/
private lemma Check.off_block (hf : Check M V f) (hz : 0 ∈ V)
    (hV : AddSubgroup.closure V = ⊤) {A B : Set J} (hd : Disjoint A B)
    (hA : Submodule.span F (M '' A) = ⊤) (hB : Submodule.span F (M '' B) = ⊤)
    (j : J) (hj : j ∉ B) (a : F) : f j a = 0 := by
  let P (x : S) := ∀ u v : J → F, (∀ i ∈ B, u i = 0) → (∀ i ∈ B, v i = 0) →
    syn M u = x + syn M v → total f u = total f v
  have step (x : S) (hx : x ∈ V) : P x := by
    intro u v hu hv huv
    obtain ⟨w, hw, he⟩ := lift_block hB (-syn M v)
    have hu' : u + w ∈ code M V := by
      change syn M (u + w) ∈ V
      rwa [map_add, huv, he, add_neg_cancel_right]
    have hv' : v + w ∈ code M V := by
      change syn M (v + w) ∈ V
      rwa [map_add, he, add_neg_cancel]
    have h := (hf.van _ hu').trans (hf.van _ hv').symm
    rw [hf.plus hu hw, hf.plus hv hw] at h
    exact add_right_cancel h
  have all (x : S) : P x := by
    have hx : x ∈ AddSubgroup.closure V := by rw [hV]; trivial
    induction hx using AddSubgroup.closure_induction with
    | mem y hy => exact step y hy
    | zero => exact step _ hz
    | add y z _ _ py pz =>
      intro u v hu hv huv
      obtain ⟨w, hw, he⟩ := lift_block hA (z + syn M v)
      have hw' : ∀ i ∈ B, w i = 0 := fun i hi => hw i (Set.disjoint_right.mp hd hi)
      exact (py u w hu hw' (by rw [huv, he, add_assoc])).trans (pz w v hw' hv he)
    | neg y _ py =>
      intro u v hu hv huv
      exact (py v u hv hu (by rw [huv, add_neg_cancel_left])).symm
  have h := all (syn M (Pi.single j a)) (Pi.single j a) 0
    (fun i hi => Pi.single_eq_of_ne (show i ≠ j by rintro rfl; contradiction) _)
    (fun _ _ => rfl) (by simp)
  simpa [total, Pi.single_apply, apply_ite (f _), hf.norm] using h

theorem no_checks (hM : TwoBlocks F M) (hz : 0 ∈ V) (hV : AddSubgroup.closure V = ⊤)
    {f : J → F → G} (hf : Check M V f) : ∀ j a, f j a = 0 := by
  obtain ⟨A, B, hd, hA, hB⟩ := hM
  intro j a
  by_cases hj : j ∈ B
  · exact hf.off_block hz hV hd.symm hB hA j (Set.disjoint_right.mp hd hj) a
  · exact hf.off_block hz hV hd hA hB j hj a

private lemma relabel_sub (σ : Equiv.Perm J) (π : J → Equiv.Perm F) (w : J → F) :
    relabel σ π w - relabel σ π 0 =
      ∑ j, Pi.single (σ j) (π j (w j) - π j 0) := by
  funext k
  rw [Finset.sum_apply, Fintype.sum_eq_single (σ.symm k)]
  · simp [relabel]
  · intro j hj
    exact Pi.single_eq_of_ne (show k ≠ σ j by rintro rfl; simp at hj) _

/-- The quotient by the direction of the affine span yields a normalized check.
If this check is trivial, every difference from the relabelled origin lies in the direction. -/
theorem full_rank (hM : TwoBlocks F M) (hz : 0 ∈ V) (hV : AddSubgroup.closure V = ⊤)
    (σ : Equiv.Perm J) (π : J → Equiv.Perm F) :
    affineSpan F (relabel σ π '' code M V) = ⊤ := by
  let L := affineSpan F (relabel σ π '' code M V)
  have hL (w : J → F) (hw : w ∈ code M V) : relabel σ π w ∈ L :=
    subset_affineSpan F _ ⟨w, hw, rfl⟩
  have h0 := hL 0 (by simpa [code] using hz)
  let P := L.direction
  let g : J → F → ((J → F) ⧸ P) :=
    fun j a => P.mkQ (Pi.single (σ j) (π j a - π j 0))
  have hsum (w : J → F) :
      total g w = P.mkQ (relabel σ π w - relabel σ π 0) := by
    rw [relabel_sub, map_sum]
    rfl
  have hg : Check M V g := by
    refine ⟨fun j => by simp [g], ?_⟩
    intro w hw
    rw [hsum, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact AffineSubspace.vsub_mem_direction (hL w hw) h0
  have hall := no_checks hM hz hV hg
  have htop : P = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro x
    let w : J → F := fun j => (π j).symm ((x + relabel σ π 0) (σ j))
    have hw : relabel σ π w = x + relabel σ π 0 := by
      funext k
      simp [relabel, w]
    have h : total g w = 0 := Finset.sum_eq_zero fun j _ => hall j _
    rwa [hsum, hw, add_sub_cancel_right, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  exact (AffineSubspace.direction_eq_top_iff_of_nonempty (s := L) ⟨_, h0⟩).mp htop

end KrotovTwo
