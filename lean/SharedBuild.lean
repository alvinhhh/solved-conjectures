import SharedCount
import SharedSplit
import SharedClean

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace OrderCover
open Finset

theorem build {d r : ℕ} (h : r + 3 ≤ d)
    (witness : ∀ (T : Finset (A d)) {n : ℕ} (p : Fin n → List (A d))
      (B : Fin n → Finset (A d)), 3 ≤ (Finset.univ \ T).card →
      covers (Finset.univ \ T) Finset.univ p B →
      (∀ j, (p j).Nodup ∧ (p j).toFinset = Finset.univ \ T) →
      ∀ S : Finset (A d), S.Nonempty → ∀ x ∉ S,
        SimpleServes (cleanEdges (edges Finset.univ T Finset.univ p
          (fun j => seedOrder (p j) T.toList) B)) S x) :
    ∃ E : Finset (Edge (A d)), Complete E ∧ (∀ S, ∀ x ∉ S, SimpleServes E S x) ∧
      2 * E.card ≤ cost2 d r := by
  classical
  obtain ⟨T, sub, size⟩ := exists_subset_card_eq
    (show r ≤ (univ : Finset (A d)).card by rw [card_fin]; omega)
  have coreSize : (univ \ T).card = d - r := by
    rw [card_sdiff_of_subset sub, card_fin, size]
  obtain ⟨P, dec⟩ := decompose (univ \ T)
  obtain ⟨p, B, cover, good, rows, weight⟩ := chains _ P dec
  rw [coreSize] at rows weight
  let seed := fun j => seedOrder (p j) T.toList
  let E := edges univ T univ p seed B
  obtain ⟨complete, simple⟩ := complete_of_nonempty (by omega : 2 ≤ d) E
    (witness T p B (by omega) cover fun j => ⟨(good j).1, (good j).2.1⟩)
  refine ⟨cleanEdges E, complete, simple, ?_⟩
  have bound := (shared_cover seed cover (fun j _ => (good j).2.2) sub).2
  have cleaned : (cleanEdges E).card ≤ E.card := card_filter_le _ _
  refine (Nat.mul_le_mul_left 2 (cleaned.trans bound)).trans ?_
  have len (j : Fin P.length) : (p j).length = d - r := by
    rw [← List.toFinset_card_of_nodup (good j).1, (good j).2.1, coreSize]
  -- Add the bottom sizes back before using the chain weight identity.
  have balance :
      (∑ j, 2 * (d - (B j).card)) + (∑ j, 2 * (B j).card) =
        (d - r - 1 + 2 * r) * P.length + (d - r + 1) * P.length := by
    rw [← sum_add_distrib, ← Nat.add_mul,
      show d - r - 1 + 2 * r + (d - r + 1) = 2 * d by omega]
    calc
      _ = ∑ _j : Fin P.length, 2 * d := by
        refine sum_congr rfl fun j _ => ?_
        have le : (B j).card ≤ d := by
          have subSize := card_le_card (good j).2.2
          omega
        rw [← Nat.mul_add, Nat.sub_add_cancel le]
      _ = _ := by simp [Nat.mul_comm]
  have residual : (∑ j, 2 * (d - (B j).card)) =
      (d - r - 1 + 2 * r) * P.length + 2 ^ (d - r) := by omega
  simp only [len, size, card_fin, sum_add_distrib, sum_const, smul_eq_mul]
  rw [← mul_sum, Nat.mul_add, Nat.mul_left_comm 2 (2 ^ r), mul_sum, residual,
    Nat.mul_comm P.length (d - r), ← Nat.mul_assoc, rows]
  exact le_rfl

end OrderCover
