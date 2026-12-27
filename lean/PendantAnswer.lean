import PendantBlue
import PendantCliques
import PendantLinks
import PendantReserve
import PendantSwitch
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup

/-! Exact small-k bounds relative to the ordinary even-cycle Ramsey theorem. -/
namespace PendantAnswer

open Finset PendantFlip

private theorem rotated_index {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (finRotate n i).val = (i.val + 1) % n := by
  have : NeZero n := ⟨by omega⟩
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)]

/-- The representative lists from Jackson's covering theorem give the
cyclic maps used in the two changes of color. -/
theorem incidence {α : Type*} {L : ℕ} (hL : 2 ≤ L) : StrictRows α L := by
  classical
  intro R D row hR hD hrow
  obtain ⟨xs,ys,hxs,hy,hfirst,hnext⟩ :=
    PendantSwitch.strict_cycle (X := row) (S := R) (D := D) (a := L)
      (by omega) (by omega) (by omega) hrow
  have hx : xs.Nodup := Multiset.coe_nodup.mp (hxs.symm ▸ R.nodup)
  have nx : xs.length = L := by
    rw [← Multiset.coe_card, hxs]
    exact hR
  have ny := hfirst.length_eq.symm.trans nx
  let ix : Fin L → Fin xs.length := fun i => ⟨i.val, by omega⟩
  let iy : Fin L → Fin ys.length := fun i => ⟨i.val, by omega⟩
  have injx : Function.Injective ix := fun _ _ h => Fin.ext (congrArg (fun i : Fin xs.length => i.val) h)
  have injy : Function.Injective iy := fun _ _ h => Fin.ext (congrArg (fun i : Fin ys.length => i.val) h)
  refine ⟨xs.get ∘ ix, ys.get ∘ iy, hx.injective_get.comp injx,
    hy.injective_get.comp injy, ?_, ?_⟩
  · intro i
    change xs.get (ix i) ∈ R.val
    rw [← hxs]
    exact List.get_mem _ _
  · intro i
    refine ⟨hfirst.get (ix i).isLt (iy i).isLt, ?_⟩
    have hi : i.val < (xs.rotate 1).length := by rw [List.length_rotate, nx]; exact i.isLt
    have hh : ys.get (iy i) ∈ row ((xs.rotate 1).get ⟨i.val,hi⟩) :=
      hnext.get hi (iy i).isLt
    have he : (xs.rotate 1).get ⟨i.val,hi⟩ = xs.get (ix (finRotate L i)) := by
      rw [List.get_rotate_one]
      apply congrArg xs.get
      apply Fin.ext
      change (i.val + 1) % xs.length = (finRotate L i).val
      rw [nx, rotated_index hL]
    rw [he] at hh
    exact hh

/-- Any single monochromatic cycle of the right order forces a pendant
copy on this host. No Ramsey or incidence hypothesis is needed here. -/
theorem from_cycle {α : Type*} [DecidableEq α] {χ : α → α → Bool}
    {V C : Finset α} {L k : ℕ} {c : Bool}
    (hsym : ∀ x y, χ x y = χ y x) (hV : V.card = 3 * L + k - 1)
    (hk : 1 ≤ k) (hlt : k < L) (hC : C ⊆ V) (hcy : Cycle χ c L C) :
    HasPendant χ V L k :=
  pendant_of_cycle hsym hV hk hlt (incidence (by omega)) hC hcy

/-- Matching forcing and avoiding colorings below the midpoint.
The only mathematical input is the ordinary cycle guarantee on 3L-1
vertices, stated for subsets of the upper-bound host. -/
theorem below_midpoint {L k : ℕ} (hk : 1 ≤ k) (hlt : k < L)
    (hOrd : ∀ χ : Fin (3*L+k-1) → Fin (3*L+k-1) → Bool,
      (∀ x y, χ x y = χ y x) →
      ∀ S : Finset (Fin (3*L+k-1)), S.card = 3*L-1 → ∃ c C, C ⊆ S ∧ Cycle χ c L C) :
    (∀ χ : Fin (3*L+k-1) → Fin (3*L+k-1) → Bool,
      (∀ x y, χ x y = χ y x) → HasPendant χ univ L k) ∧
    (∃ χ : Fin (3*L+k-2) → Fin (3*L+k-2) → Bool,
      (∀ x y, χ x y = χ y x) ∧ ¬ HasPendant χ univ L k) := by
  constructor
  · intro χ hsym
    apply small_k_upper hsym (by simp) hk hlt (incidence (by omega))
    exact fun S _ hs => hOrd χ hsym S hs
  · rw [show 3*L+k-2 = (2*L+k-1)+(L-1) by omega]
    exact ⟨_, PendantCliques.symmetric, PendantCliques.lower_small (by omega)⟩

#print axioms incidence
#print axioms from_cycle
#print axioms below_midpoint
end PendantAnswer
