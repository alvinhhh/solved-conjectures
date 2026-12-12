import KnappThreshold

/-! Contributions indexed by an initial-element union U and a restriction W ⊆ U. -/
noncomputable section
open Finset
open scoped Classical
namespace Knapp
variable {α : Type*} [DecidableEq α]

lemma alt_shift (G : IntervalGreedoid α) (W : Finset α) {k : ℕ} (hr : rank G W ≤ k) :
    alt G k W = (-1 : ℤ) ^ (k - rank G W) * alt G (rank G W) W := by
  unfold alt
  rw [Finset.mul_sum]
  refine sum_congr rfl fun D hd => ?_
  by_cases hf : G.feasible D
  · have he := card_le_rank G hf (mem_powerset.mp hd)
    rw [ite_eq_left hf, ite_eq_left hf, ← pow_add, show k - rank G W + (rank G W - D.card) =
      k - D.card by omega]
  · simp [hf]

lemma alt_invert (G : IntervalGreedoid α) (U : Finset α) {k : ℕ} (hu : rank G U = k) :
    (∑ W ∈ U.powerset, (-1 : ℤ) ^ (U \ W).card * alt G k W) =
      if G.feasible U then (1 : ℤ) else 0 := by
  unfold alt
  rw [subset_inversion U (fun I => if G.feasible I then (-1 : ℤ) ^ (k-I.card) else 0)]
  by_cases h : G.feasible U
  · rw [rank_eq_card G h] at hu
    simp [h,hu]
  · simp [h]

namespace Critical
variable {G : IntervalGreedoid α} {E S N : Finset α}
  {b : Finset α → Finset α} {k : ℕ} (h : Critical G E S N b k)
include h

lemma test_low {U W I : Finset α} (hu : U ⊆ S) (hw : W ⊆ U) (hi : I ⊆ N)
    (hr : rank G U = k) :
    rank G (W ∪ I) ≤ k ↔
      (rank G W = k → Disjoint I (unlocked G N U)) := by
  have hws := hw.trans hu
  have hwa := rank_mono G hw
  constructor
  · intro hl he
    have ee := (h.low_basis hws hi hl).2
    rw [← unlocked_eq_of_rank_eq G N W U hw (he.trans hr.symm)]
    exact (h.avoids hws hi).mp ee
  · intro hdis
    have hd : Disjoint I (unlocked G N W) := by
      by_cases hq : (unlocked G N W).Nonempty
      · have hlow := h.low W hws hq
        have he : rank G W = k := by omega
        rw [unlocked_eq_of_rank_eq G N W U hw (he.trans hr.symm)]
        exact hdis he
      · rw [not_nonempty_iff_eq_empty.mp hq]
        simp
    rw [(h.avoids hws hi).mpr hd]
    exact hwa.trans hr.le

lemma test_degree {U W I J : Finset α} (hu : U ⊆ S) (hw : W ⊆ U) (hi : I ⊆ N)
    (hj : J ⊆ N \ I) (hl : rank G (W ∪ I) ≤ k) :
    (cr G b (W ∪ I) (E \ (W ∪ I)) - cr G b (W ∪ I) ((U \ W) ∪ J) =
      rank G E - k) ↔ rank G U = k ∧ Disjoint J (unlocked G N U) := by
  have hws := hw.trans hu
  have hjn := hj.trans (sdiff_subset : N \ I ⊆ N)
  obtain ⟨hb,_⟩ := h.low_basis hws hi hl
  rw [← h.threshold hu hw hjn hb]
  have hv : (U \ W) ∪ J ⊆ E :=
    union_subset (sdiff_subset.trans (hu.trans h.sub)) (hjn.trans h.ns)
  have hbe := hb.2.1.trans (hws.trans h.sub)
  have hbr := IsBasis.card_eq_rank G hb
  have hlo := rank_mono G (subset_union_left :
    b (W ∪ I) ⊆ b (W ∪ I) ∪ ((U \ W) ∪ J))
  rw [rank_eq_card G hb.1] at hlo
  have hhi := rank_mono G (union_subset hbe hv)
  have hk := h.lt
  unfold cr contractionRank
  rw [h.total hws hi _ hb]
  omega

lemma active_weight {U W I J : Finset α} (hu : U ⊆ S) (hw : W ⊆ U) (hi : I ⊆ N)
    (hj : J ⊆ N \ I) (hl : rank G (W ∪ I) ≤ k)
    (hcond : rank G U = k ∧ Disjoint J (unlocked G N U)) :
    alt G (rank G (W ∪ I)) (W ∪ I) *
      (-1 : ℤ) ^ (((U \ W) ∪ J).card - cr G b (W ∪ I) ((U \ W) ∪ J)) =
    ((-1 : ℤ) ^ (U \ W).card * alt G k W) * (-1 : ℤ) ^ J.card := by
  have hws := hw.trans hu
  have hjn := hj.trans (sdiff_subset : N \ I ⊆ N)
  obtain ⟨hb, he⟩ := h.low_basis hws hi hl
  have htop := (h.threshold hu hw hjn hb).mpr hcond
  have hbc := IsBasis.card_eq_rank G hb
  have hecr : cr G b (W ∪ I) ((U \ W) ∪ J) = k - rank G W := by
    unfold cr contractionRank
    rw [htop, hbc]
  have hle := (rank_le_card G (b (W ∪ I) ∪ ((U \ W) ∪ J))).trans
    (card_union_le _ _)
  rw [htop, hbc] at hle
  have hdis : Disjoint (U \ W) J := Disjoint.mono (sdiff_subset.trans hu) hjn h.dis
  have haw : rank G W ≤ k := he.ge.trans hl
  rw [h.low_alt hws hi hl, he, hecr,
    sign_sub (show k - rank G W ≤ ((U \ W) ∪ J).card by omega),
    card_union_of_disjoint hdis, pow_add, alt_shift G W haw]
  ring

theorem row_formula {U W I J : Finset α} (hu : U ⊆ S) (hw : W ⊆ U) (hi : I ⊆ N)
    (hj : J ⊆ N \ I) :
    rowTerm G E b k (W ∪ I) ((U \ W) ∪ J) =
      if rank G U = k ∧ (rank G W = k → Disjoint I (unlocked G N U)) ∧
          Disjoint J (unlocked G N U) then
        ((-1 : ℤ) ^ (U \ W).card * alt G k W) * (-1 : ℤ) ^ J.card
      else 0 := by
  by_cases hl : rank G (W ∪ I) ≤ k
  · unfold rowTerm
    have ha := h.test_degree hu hw hi hj hl
    split
    · rename_i hd
      have hc := ha.mp hd
      rw [ite_eq_left (show rank G U = k ∧ (rank G W = k → Disjoint I (unlocked G N U)) ∧
          Disjoint J (unlocked G N U) from ⟨hc.1, (h.test_low hu hw hi hc.1).mp hl, hc.2⟩)]
      exact h.active_weight hu hw hi hj hl hc
    · rename_i hn
      symm
      exact ite_eq_right fun hh => hn (ha.mpr ⟨hh.1,hh.2.2⟩)
  · have hae := union_subset ((hw.trans hu).trans h.sub) (hi.trans h.ns)
    rw [h.overshoot hae (Nat.lt_of_not_ge hl)]
    symm
    exact ite_eq_right fun hh => hl ((h.test_low hu hw hi hh.1).mpr hh.2.1)

end Critical
#print axioms Critical.row_formula
end Knapp
