import KnappRows

/-! The first rank at which an element without a feasible singleton can occur. -/
open Finset
open scoped Classical
noncomputable section
namespace Knapp
variable {α : Type*} [DecidableEq α]

structure Critical (G : IntervalGreedoid α) (E S N : Finset α)
    (b : Finset α → Finset α) (k : ℕ) : Prop where
  singles : S = singletons G E
  rest : N = E \ S
  choose : Selects G E b
  full : rank G S = rank G E
  low : MinRank G S N k
  lt : k < rank G E

namespace Critical
variable {G : IntervalGreedoid α} {E S N : Finset α}
  {b : Finset α → Finset α} {k : ℕ} (h : Critical G E S N b k)
include h

lemma sub : S ⊆ E := by rw [h.singles]; exact filter_subset _ _
lemma ns : N ⊆ E := by rw [h.rest]; exact sdiff_subset
lemma dis : Disjoint S N := by rw [h.rest]; exact disjoint_sdiff_self_right
lemma whole : S ∪ N = E := by rw [h.rest]; exact union_sdiff_of_subset h.sub

lemma hered : HereditaryOn G S := by
  rw [h.singles]
  exact fun F hf hF A hA => (singleton_restriction_hereditary G E F ⟨hf,hF⟩ A hA).1

/-- A non-initial element in a feasible set of size ≤ k would already be
unlocked by fewer than k initial elements. -/
lemma small {D : Finset α} (hf : G.feasible D) (hd : D ⊆ E)
    (hk : D.card ≤ k) : D ⊆ S := by
  by_contra hn
  let U := D ∩ S
  have hu : U ⊆ S := inter_subset_right
  have hue : U ⊆ D := inter_subset_left
  have hut : U.card < D.card := card_lt_card ⟨hue, fun hs => hn (hs.trans hu)⟩
  obtain ⟨B,hb⟩ := exists_basis G U
  have hbu := card_le_card hb.2.1
  obtain ⟨e,he,heB,hf'⟩ := G.augment D B hf hb.1 (hbu.trans_lt hut)
  have hns : e ∉ S := by
    intro hs
    have hle := hb.2.2 (insert e B) hf' (insert_subset (mem_inter.mpr ⟨he,hs⟩) hb.2.1)
    rw [card_insert_of_notMem heB] at hle
    omega
  have hen : e ∈ N := by rw [h.rest]; exact mem_sdiff.mpr ⟨hd he,hns⟩
  have hne : (unlocked G N U).Nonempty :=
    ⟨e,(mem_unlocked G N U e).mpr ⟨hen,(rank_insert_gt_iff G U B e hb).mpr ⟨heB,hf'⟩⟩⟩
  exact (Nat.not_lt.mpr (h.low U hu hne)) ((rank_le_card G U).trans_lt (hut.trans_le hk))

lemma avoids {U J : Finset α} (hu : U ⊆ S) (hj : J ⊆ N) :
    rank G (U ∪ J) = rank G U ↔ Disjoint J (unlocked G N U) := by
  have hd := Disjoint.mono hu hj h.dis
  obtain ⟨D,hD⟩ := exists_basis G U
  have hle := rank_mono G (subset_union_left : U ⊆ U ∪ J)
  constructor
  · intro he
    apply disjoint_left.mpr
    intro e heJ heQ
    have hh := (rank_insert_gt_iff G U D e hD).mp ((mem_unlocked G N U e).mp heQ).2
    exact (Nat.ne_of_lt ((rank_unlock_iff G U J D hD hd).mpr ⟨e,heJ,hh.2⟩)) he.symm
  · intro hno
    apply le_antisymm _ hle
    by_contra hgt
    obtain ⟨e,hej,he⟩ := (rank_unlock_iff G U J D hD hd).mp (Nat.lt_of_not_ge hgt)
    have hn : e ∉ D := fun heD => disjoint_left.mp hd (hD.2.1 heD) hej
    exact disjoint_left.mp hno hej ((mem_unlocked G N U e).mpr
      ⟨hj hej,(rank_insert_gt_iff G U D e hD).mpr ⟨hn,he⟩⟩)

lemma overshoot {D : Finset α} (hd : D ⊆ E) (hhigh : k < rank G D)
    (V : Finset α) : rowTerm G E b k D V = 0 := by
  have hb := h.choose D hd
  have hl := rank_mono G (union_subset (hb.2.1.trans hd) (sdiff_subset : E \ D ⊆ E))
  have hb' := IsBasis.card_eq_rank G hb
  have hne : cr G b D (E \ D) - cr G b D V ≠ rank G E - k := by
    unfold cr contractionRank
    have := h.lt
    omega
  exact ite_eq_right hne

lemma low_basis {W I : Finset α} (hw : W ⊆ S) (hi : I ⊆ N)
    (hl : rank G (W ∪ I) ≤ k) :
    IsBasis G (b (W ∪ I)) W ∧ rank G (W ∪ I) = rank G W := by
  have hae := union_subset (hw.trans h.sub) (hi.trans h.ns)
  have ha := h.choose _ hae
  have he := IsBasis.card_eq_rank G ha
  have hbs := h.small ha.1 (ha.2.1.trans hae) (he.le.trans hl)
  have hb : IsBasis G (b (W ∪ I)) W := by
    refine ⟨ha.1,?_,fun D hf hd => ha.2.2 D hf (hd.trans subset_union_left)⟩
    intro x hx
    exact (mem_union.mp (ha.2.1 hx)).resolve_right fun hxi =>
      disjoint_left.mp h.dis (hbs hx) (hi hxi)
  exact ⟨hb, he.symm.trans (IsBasis.card_eq_rank G hb)⟩

lemma low_alt {W I : Finset α} (hw : W ⊆ S) (hi : I ⊆ N)
    (hl : rank G (W ∪ I) ≤ k) (a : ℕ) :
    alt G a (W ∪ I) = alt G a W := by
  have hae := union_subset (hw.trans h.sub) (hi.trans h.ns)
  unfold alt
  symm
  apply Finset.sum_subset (powerset_mono.mpr subset_union_left)
  intro D hd hn
  have hs := mem_powerset.mp hd
  have hnF : ¬G.feasible D := by
    intro hf
    have hds := h.small hf (hs.trans hae) ((card_le_rank G hf hs).trans hl)
    apply hn
    refine mem_powerset.mpr fun x hx => ?_
    exact (mem_union.mp (hs hx)).resolve_right fun hxi =>
      disjoint_left.mp h.dis (hds hx) (hi hxi)
  exact ite_eq_right hnF

/-- A basis of the restriction can be extended inside S without any new element of W. -/
lemma total {W I : Finset α} (hw : W ⊆ S) (hi : I ⊆ N) (B : Finset α)
    (hb : IsBasis G B W) :
    rank G (B ∪ (E \ (W ∪ I))) = rank G E := by
  obtain ⟨D,hd,hds⟩ := basis_extension_avoids G S S W B (Subset.refl _) hw hb h.hered
  have hsub : S \ W ⊆ E \ (W ∪ I) := by
    intro x hx
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨h.sub hs, fun hin => disjoint_left.mp h.dis hs
      (hi ((mem_union.mp hin).resolve_left hn))⟩
  have he := card_le_rank G hd.1 (hds.trans (union_subset_union (Subset.refl B) hsub))
  rw [IsBasis.card_eq_rank G hd, h.full] at he
  exact le_antisymm (rank_mono G (union_subset (hb.2.1.trans (hw.trans h.sub)) sdiff_subset)) he

lemma threshold {U W J B : Finset α} (hu : U ⊆ S) (hw : W ⊆ U) (hj : J ⊆ N)
    (hb : IsBasis G B W) :
    rank G (B ∪ ((U \ W) ∪ J)) = k ↔
      rank G U = k ∧ Disjoint J (unlocked G N U) := by
  rw [← union_assoc]
  have he := (basis_threshold_eq G S U W B J hu hw hb h.hered
    (Disjoint.mono hu hj h.dis)).trans (h.avoids hu hj)
  constructor
  · intro ht
    have hdis : Disjoint J (unlocked G N U) := by
      by_contra hn
      have hq : (unlocked G N U).Nonempty := by
        by_contra hem
        exact hn (by rw [not_nonempty_iff_eq_empty.mp hem]; simp)
      have hge := h.low U hu hq
      obtain ⟨D,hD,hDX⟩ := basis_extension_avoids G S U W B hu hw hb h.hered
      have hle := card_le_rank G hD.1 (hDX.trans (subset_union_left :
        B ∪ (U \ W) ⊆ (B ∪ (U \ W)) ∪ J))
      rw [IsBasis.card_eq_rank G hD] at hle
      exact hn (he.mp (le_antisymm (ht.le.trans hge) hle))
    exact ⟨(he.mpr hdis).symm.trans ht,hdis⟩
  · rintro ⟨hr,hd⟩
    exact (he.mpr hd).trans hr
end Critical

#print axioms Critical.small
#print axioms Critical.threshold
end Knapp
