import NineTokenReduction
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Max

/-!
The deletion chain for the inner search. All smaller ground sets are
subsets of Fin 9. This avoids any choice of labels after a deletion.
-/

namespace NineToken

open Finset

def onPoints (F : Family) (S : Block) : Family := F.filter (· ⊆ S)

theorem mem_onPoints {F : Family} {S x : Block} :
    x ∈ onPoints F S ↔ x ∈ F ∧ x ⊆ S := mem_filter

theorem missing_restrict (U : Family) (S : Block) :
    onPoints (missing (onPoints U S)) S = onPoints (missing U) S := by
  ext x
  simp only [mem_onPoints, mem_missing]
  by_cases h : x ⊆ S
  · have he : Contains (onPoints U S) x ↔ Contains U x := by
      constructor
      · rintro ⟨t, ht, htx⟩
        exact ⟨t, (mem_onPoints.mp ht).1, htx⟩
      · rintro ⟨t, ht, htx⟩
        exact ⟨t, mem_onPoints.mpr ⟨ht, htx.trans h⟩, htx⟩
    rw [he]
  · simp [h]

theorem incidence_sum {F : Family} {k : ℕ} (h : Uniform k F) (S : Block) :
    (∑ i ∈ S, (onPoints F (S.erase i)).card) = (S.card - k) * (onPoints F S).card := by
  have he (i : Fin 9) : onPoints F (S.erase i) =
      (onPoints F S).bipartiteAbove (fun (v : Fin 9) (x : Block) => v ∉ x) i := by
    ext x
    simp only [mem_onPoints, subset_erase, mem_bipartiteAbove, and_assoc]
  simp_rw [he]
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, Nat.mul_comm]
  apply sum_const_nat
  intro x hx
  obtain ⟨hx, hs⟩ := mem_onPoints.mp hx
  have hb : S.bipartiteBelow (fun (v : Fin 9) (y : Block) => v ∉ y) x = S \ x := by
    ext i
    simp only [mem_bipartiteBelow, mem_sdiff]
  rw [hb, card_sdiff_of_subset hs, h x hx]

noncomputable def score (U : Family) (S : Block) : ℕ :=
  (onPoints (missing U) S).card + 2 * (onPoints U S).card

theorem score_sum {U : Family} (hu : Uniform 3 U) (S : Block) :
    (∑ i ∈ S, score U (S.erase i)) =
      (S.card - 4) * (onPoints (missing U) S).card +
        2 * ((S.card - 3) * (onPoints U S).card) := by
  unfold score
  rw [sum_add_distrib, ← mul_sum, incidence_sum (missing_uniform U), incidence_sum hu]

private theorem average {U : Family} {S : Block} {m : ℕ}
    (ht : (∑ i ∈ S, score U (S.erase i)) < S.card * (m + 1)) :
    ∃ i ∈ S, score U (S.erase i) ≤ m := by
  by_contra h
  have hh (i : Fin 9) (hi : i ∈ S) : m + 1 ≤ score U (S.erase i) :=
    Nat.lt_of_not_ge fun hle => h ⟨i, hi, hle⟩
  have hs := sum_le_sum hh
  rw [sum_const_nat (m := m + 1) (fun _ _ => rfl)] at hs
  exact Nat.not_lt_of_ge hs ht

theorem delete_nine {U : Family} (hu : Uniform 3 U)
    (low : 5 * (missing U).card + 12 * U.card ≤ 368) :
    ∃ i ∈ (univ : Block), score U (univ.erase i) ≤ 40 := by
  apply average
  have he (F : Family) : onPoints F univ = F := by ext; simp [onPoints]
  rw [score_sum hu, he, he, card_fin]
  omega

theorem delete_eight {U : Family} {S : Block} (hu : Uniform 3 U)
    (hs : S.card = 8) (low : score U S ≤ 40) :
    ∃ i ∈ S, score U (S.erase i) ≤ 24 := by
  unfold score at low
  by_cases h : (onPoints U S).card ≤ 19
  · apply average
    rw [score_sum hu, hs]
    omega
  · have noMissing : (onPoints (missing U) S).card = 0 := by omega
    obtain ⟨i, hi, hx⟩ : ∃ i ∈ S, score U (S.erase i) ≤ 25 := by
      apply average
      rw [score_sum hu, hs]
      omega
    have hsub : onPoints (missing U) (S.erase i) ⊆ onPoints (missing U) S := by
      intro x hx
      obtain ⟨hm, hxs⟩ := mem_onPoints.mp hx
      exact mem_onPoints.mpr ⟨hm, hxs.trans (erase_subset i S)⟩
    have hzero := card_le_card hsub
    refine ⟨i, hi, ?_⟩
    unfold score at hx ⊢
    omega

theorem delete_seven {U : Family} {S : Block} (hu : Uniform 3 U)
    (hs : S.card = 7) (low : score U S ≤ 24) :
    ∃ i ∈ S, score U (S.erase i) ≤ 13 := by
  apply average
  unfold score at low
  rw [score_sum hu, hs]
  omega

/-- The seven- and eight-point stages may insist that the last added point
    minimizes the score of the deletion. The final stage needs no such rule. -/
def Chain (U : Family) : Prop :=
  ∃ S₈ S₇ S₆ : Block,
    S₈.card = 8 ∧ S₇.card = 7 ∧ S₆.card = 6 ∧ S₇ ⊆ S₈ ∧ S₆ ⊆ S₇ ∧
    score U S₈ ≤ 40 ∧ score U S₇ ≤ 24 ∧ score U S₆ ≤ 13 ∧
    (∀ i ∈ S₈, score U S₇ ≤ score U (S₈.erase i)) ∧
    (∀ i ∈ S₇, score U S₆ ≤ score U (S₇.erase i))

theorem deletion_chain {U : Family} (hu : Uniform 3 U)
    (low : 5 * (missing U).card + 12 * U.card ≤ 368) : Chain U := by
  obtain ⟨i, hi, h₈⟩ := delete_nine hu low
  let S₈ : Block := univ.erase i
  have c₈ : S₈.card = 8 := by rw [show S₈ = univ.erase i from rfl, card_erase_of_mem hi, card_fin]
  obtain ⟨a, ha, ha'⟩ := delete_eight hu c₈ h₈
  obtain ⟨j, hj, hj'⟩ := exists_min_image S₈ (fun v => score U (S₈.erase v)) ⟨a, ha⟩
  let S₇ := S₈.erase j
  have h₇ : score U S₇ ≤ 24 := (hj' a ha).trans ha'
  have c₇ : S₇.card = 7 := by rw [show S₇ = S₈.erase j from rfl, card_erase_of_mem hj, c₈]
  obtain ⟨b, hb, hb'⟩ := delete_seven hu c₇ h₇
  obtain ⟨k, hk, hk'⟩ := exists_min_image S₇ (fun v => score U (S₇.erase v)) ⟨b, hb⟩
  exact ⟨S₈, S₇, S₇.erase k, c₈, c₇, by rw [card_erase_of_mem hk, c₇],
    erase_subset _ _, erase_subset _ _, h₈, h₇, (hk' b hb).trans hb', hj', hk'⟩

end NineToken

#print axioms NineToken.missing_restrict
#print axioms NineToken.incidence_sum
#print axioms NineToken.score_sum
#print axioms NineToken.delete_nine
#print axioms NineToken.delete_eight
#print axioms NineToken.delete_seven
#print axioms NineToken.deletion_chain
