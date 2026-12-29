import SpeciesRelabel
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sets
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The isomorphism-type coefficient of the normal species

The fixed objects can be counted on the two row equivalences and the matching.
The classification theorem relating normal-form types to natural conjugacy
in the finite partition monoid is used separately.
-/

namespace NormalDiagram

open Equiv

instance networkAction (X : Type) : MulAction (Perm X) (Network X) where
  smul e G := rename e G
  one_smul := rename_id
  mul_smul e d := rename_comp d e

abbrev Types (X : Type) := Quotient (MulAction.orbitRel (Perm X) (Network X))

variable {X : Type}

def typeOf (P : Form X) : Types X := Quotient.mk _ (presentation X P)

theorem type_surjective (X : Type) : Function.Surjective (typeOf (X := X)) := by
  rintro ⟨G⟩
  refine ⟨(presentation X).symm G,?_⟩
  rw [typeOf, Equiv.apply_symm_apply]
  rfl

/-- The equivalence compares both copies of each index by the same permutation. -/
theorem type_eq_iff (P Q : Form X) :
    typeOf P = typeOf Q ↔
      ∃ e : Perm X, ∀ i j c d, Q.val.r (e i,c) (e j,d) ↔ P.val.r (i,c) (j,d) := by
  rw [eq_comm,typeOf,typeOf,Quotient.eq]
  change (∃ e : Perm X, rename e (presentation X P) = presentation X Q) ↔ _
  apply exists_congr
  intro e
  rw [← natural, Equiv.apply_eq_iff_eq,form_eq_iff]

theorem network_finite (X : Type) [Finite X] : Finite (Network X) := by
  classical
  let := Fintype.ofFinite X
  let f : Network X → (X × Bool → X × Bool → Prop) :=
    fun G => ((presentation X).symm G).val.r
  apply Finite.of_injective f
  intro G H h
  apply (presentation X).symm.injective
  apply Subtype.ext
  exact Setoid.ext fun i j => Iff.of_eq (congrFun (congrFun h i) j)

theorem types_finite (X : Type) [Finite X] : Finite (Types X) := by
  have := network_finite X
  unfold Types
  infer_instance

def fixes (e : Perm X) (G : Network X) : Prop :=
  (∀ i j c, (G.val.side c).r (e i) (e j) ↔ (G.val.side c).r i j) ∧
  ∀ i j, G.val.link (e i) (e j) ↔ G.val.link i j

def fixedEquiv (e : Perm X) :
    {G : Network X // fixes e G} ≃ MulAction.fixedBy (Network X) e where
  toFun G := ⟨G.val,(network_eq_iff e G.val G.val).mpr G.property⟩
  invFun G := ⟨G.val,(network_eq_iff e G.val G.val).mp G.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem types_count (X : Type) [Fintype X] [DecidableEq X] :
    (∑ e : Perm X, Nat.card {G : Network X // fixes e G}) =
      Nat.card (Types X) * (Fintype.card X).factorial := by
  classical
  have := network_finite X
  let := Fintype.ofFinite (Network X)
  let := Fintype.ofFinite (Types X)
  calc
    _ = ∑ e : Perm X, Fintype.card (MulAction.fixedBy (Network X) e) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [Nat.card_congr (fixedEquiv e), Nat.card_eq_fintype_card]
    _ = _ := by
      rw [MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group, Fintype.card_perm,
        Nat.card_eq_fintype_card]

theorem coefficient (n : ℕ) : Nat.card (Types (Fin n)) =
    (∑ e : Perm (Fin n), Nat.card {G : Network (Fin n) // fixes e G}) / n.factorial := by
  rw [types_count,Fintype.card_fin,Nat.mul_div_cancel _ (Nat.factorial_pos n)]

end NormalDiagram
