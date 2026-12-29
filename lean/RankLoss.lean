import RankCapacity
import RankPlaces
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The count of unrepresented voters dominates the size of a region
minus the sum of its elected candidates' capacities. -/

set_option autoImplicit false

noncomputable section
namespace RankElection
open Finset RankCuts
open scoped Classical

variable {s : ℕ}

def leftAt (P : Poll s) (W : Finset (Name s)) (r : Cut) (g : Zone) :
    Finset (Voter s) :=
  univ.filter fun v => zone v = g ∧ ∀ c ∈ W, ¬ Top P v (limit s r) c

theorem leftAt_iff (P : Poll s) (W : Finset (Name s)) (r : Cut) (g : Zone) (v : Voter s) :
    v ∈ leftAt P W r g ↔ zone v = g ∧ ∀ c ∈ W, ¬ Top P v (limit s r) c := by
  simp only [leftAt, mem_filter, mem_univ, true_and]

def actual (P : Poll s) (W : Finset (Name s)) : Remaining where
  pool r := (leftAt P W r none).card
  col r i := (leftAt P W r (some (some i))).card
  z r := (leftAt P W r (some none)).card

theorem Layout.loss {P : Poll s} (h : Layout P) (hs : 1 ≤ s)
    (W : Finset (Name s)) (r : Cut) (g : Zone) (hg : Allowed W g)
    (X : Finset (Row s)) (hx : ∀ j ∈ X, g = none ∨ j ∈ missing W) :
    X.card * (spots s g).card ≤ (leftAt P W r g).card +
      ∑ c ∈ W, cost s r g (category c) := by
  let Z := X ×ˢ spots s g
  let hit := fun c => Z.filter fun v => Top P v (limit s r) c
  have bound : ∀ c ∈ W, (hit c).card ≤ cost s r g (category c) := by
    intro c hc
    apply h.capacity hs r hg hc
    intro v hv
    obtain ⟨hvZ,hva⟩ := mem_filter.mp hv
    obtain ⟨hvX,hvs⟩ := mem_product.mp hvZ
    exact ⟨(mem_spots v.2 g).mp hvs, hx v.1 hvX, hva⟩
  have sub : Z ⊆ leftAt P W r g ∪ W.biUnion hit := by
    intro v hv
    apply mem_union.mpr
    by_cases hc : ∃ c ∈ W, Top P v (limit s r) c
    · obtain ⟨c,hcw,hca⟩ := hc
      exact Or.inr (mem_biUnion.mpr ⟨c,hcw,mem_filter.mpr ⟨hv,hca⟩⟩)
    · exact Or.inl ((leftAt_iff P W r g v).mpr
        ⟨(mem_spots v.2 g).mp (mem_product.mp hv).2, fun c hw ht => hc ⟨c,hw,ht⟩⟩)
  rw [← card_product]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum bound)) _))

theorem Layout.coverage {P : Poll s} (h : Layout P) (hs : 1 ≤ s)
    (W : Finset (Name s)) (hw : W.card = seats s) :
    Coverage s (project category W) (unused category W) (actual P W) := by
  constructor
  · intro r
    have hl := h.loss hs W r none trivial univ (fun _ _ => Or.inl rfl)
    rw [card_univ, row_card, spots_pool, Nat.mul_one, cost_pool] at hl
    exact hl
  · intro r i hi
    have hl := h.loss hs W r (some (some i)) hi (missing W) (fun _ hm => Or.inr hm)
    rw [spots_ordinary, missing_card W hw, Nat.mul_comm, cost_col, ← Nat.add_assoc] at hl
    exact hl
  · intro r
    have hl := h.loss hs W r (some none) trivial (missing W) (fun _ hm => Or.inr hm)
    rw [spots_special, missing_card W hw, Nat.mul_comm, cost_z, ← Nat.add_assoc] at hl
    exact hl

end RankElection
