import NineTokenGraph

/-!
A necessary condition for a small dominating set. Replace duplicate triples
simultaneously. The budget remains an inequality throughout, so no padding
argument is required. The constraints for pair vertices can then be discarded.
-/

namespace NineToken

open Finset

def Hits (Q G : Family) : Prop :=
  ∀ x : Block, x.card = 3 → Inside Q x ∨ Contains G x

noncomputable def missing (U : Family) : Family := by
  classical
  exact (univ.powersetCard 4).filter fun x => ¬ Contains U x

theorem mem_missing {x : Block} {U : Family} :
    x ∈ missing U ↔ x.card = 4 ∧ ¬ Contains U x := by
  classical
  rw [missing, mem_filter, mem_powersetCard_univ]

theorem missing_uniform (U : Family) : Uniform 4 (missing U) :=
  fun _ hx => (mem_missing.mp hx).1

private theorem pair_selector :
    ∃ p : Block → Block, ∀ t : Block, t.card = 3 → p t ⊆ t ∧ (p t).card = 2 := by
  have h (t : Block) : ∃ y : Block, t.card = 3 → y ⊆ t ∧ y.card = 2 := by
    by_cases ht : t.card = 3
    · obtain ⟨y, hy, hk⟩ := exists_subset_card_eq (s := t) (n := 2) (by omega)
      exact ⟨y, fun _ => ⟨hy, hk⟩⟩
    · exact ⟨∅, fun he => (ht he).elim⟩
  exact ⟨fun t => Classical.choose (h t), fun t => Classical.choose_spec (h t)⟩

/-- Each duplicate pays for one chosen pair. Coinciding choices, including
    choices already in G, can only reduce the cost of the new family. -/
theorem replace_duplicates {Q A B G : Family} (hl : Legal Q A B G) (hc : Covers Q A B G) :
    ∃ G' : Family, Uniform 2 G' ∧ Hits Q G' ∧
      (A ∪ B).card + G'.card ≤ A.card + B.card + G.card := by
  obtain ⟨_, ha, _, hg⟩ := hl
  obtain ⟨p, hp⟩ := pair_selector
  refine ⟨G ∪ (A ∩ B).image p, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_union.mp hx with h | h
    · exact hg x h
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp h
      exact (hp t (ha t (mem_inter.mp ht).1)).2
  · intro t ht
    rcases hc.2.1 t ht with h | h | ⟨y, hy, hsub⟩
    · exact .inr ⟨p t, mem_union.mpr (.inr (mem_image_of_mem p (mem_inter.mpr h))),
        (hp t ht).1⟩
    · exact .inl h
    · exact .inr ⟨y, mem_union.mpr (.inl hy), hsub⟩
  · have h₁ := card_union_add_card_inter A B
    have h₂ := card_union_le G ((A ∩ B).image p)
    have h₃ : ((A ∩ B).image p).card ≤ (A ∩ B).card := card_image_le
    omega

structure Reduced (Q U G : Family) : Prop where
  quads : Uniform 4 Q
  triples : Uniform 3 U
  pairs : Uniform 2 G
  required : missing U ⊆ Q
  hits : Hits Q G

theorem reduce_domination {D : Selection} (h : Dominates D) :
    ∃ Q U G : Family, Reduced Q U G ∧ U.card + Q.card + G.card ≤ D.card := by
  obtain ⟨Q, A, B, G, _, hcard, hl, hc⟩ := decompose h
  obtain ⟨G', hg, hh, hcost⟩ := replace_duplicates hl hc
  refine ⟨Q, A ∪ B, G', ⟨hl.1, ?_, hg, ?_, hh⟩, by omega⟩
  · intro x hx
    exact (mem_union.mp hx).elim (hl.2.1 x) (hl.2.2.1 x)
  · intro x hx
    obtain ⟨h4, hmiss⟩ := mem_missing.mp hx
    exact (hc.1 x h4).resolve_right hmiss

/-- After paying for all missing 4-sets, only the triples outside their
    shadow need to be covered by the remaining 4-sets and chosen pairs. -/
def ResidualHit (U E G : Family) : Prop :=
  ∀ t : Block, t.card = 3 → ¬ Inside (missing U) t → Inside E t ∨ Contains G t

theorem residual_cover {Q U G : Family} (h : Reduced Q U G) :
    ∃ E : Family, Uniform 4 E ∧ E.card + (missing U).card = Q.card ∧ ResidualHit U E G := by
  refine ⟨Q \ missing U, fun x hx => h.quads x (mem_sdiff.mp hx).1,
    card_sdiff_add_card_eq_card h.required, ?_⟩
  intro t ht hn
  rcases h.hits t ht with ⟨x, hx, hs⟩ | hp
  · exact .inl ⟨x, mem_sdiff.mpr ⟨hx, fun hm => hn ⟨x, hm, hs⟩⟩, hs⟩
  · exact .inr hp

theorem outer_budget {Q U G : Family} (h : Reduced Q U G)
    (cost : U.card + Q.card + G.card ≤ 44)
    (high : 369 ≤ 5 * (missing U).card + 12 * U.card) :
    7 * Q.card + 12 * G.card ≤ 159 ∧ G.card ≤ 13 := by
  have := card_le_card h.required
  omega

/-- If all chosen 4-sets are forced, an independent 4-set cannot contain
    any chosen triple. That would be a triple which the forced sets must
    cover and which none of them can contain. -/
theorem independent_forced {Q U G : Family} (h : Reduced Q U G)
    (tight : (missing U).card = Q.card) {x : Block} (hx : x.card = 4)
    (hind : ¬ Contains G x) : x ∈ Q := by
  have heq := eq_of_subset_of_card_le h.required tight.ge
  apply h.required
  refine mem_missing.mpr ⟨hx, ?_⟩
  rintro ⟨t, ht, htx⟩
  rcases h.hits t (h.triples t ht) with ⟨q, hq, htq⟩ | ⟨p, hp, hpt⟩
  · rw [← heq] at hq
    exact (mem_missing.mp hq).2 ⟨t, ht, htq⟩
  · exact hind ⟨p, hp, hpt.trans htx⟩

/-- The two numerical rows of the outer enumeration force equality, even
    when the original selection was smaller than 44. -/
theorem outer_tight {Q U G : Family} (h : Reduced Q U G)
    (cost : U.card + Q.card + G.card ≤ 44)
    (high : 369 ≤ 5 * (missing U).card + 12 * U.card)
    (rows : (G.card = 1 ∧ 21 ≤ Q.card) ∨ (G.card = 6 ∧ 12 ≤ Q.card)) :
    (missing U).card = Q.card ∧
    ((G.card = 1 ∧ Q.card = 21 ∧ U.card = 22) ∨
     (G.card = 6 ∧ Q.card = 12 ∧ U.card = 26)) := by
  have := card_le_card h.required
  omega

end NineToken

#print axioms NineToken.replace_duplicates
#print axioms NineToken.reduce_domination
#print axioms NineToken.residual_cover
#print axioms NineToken.outer_budget
#print axioms NineToken.independent_forced
#print axioms NineToken.outer_tight
