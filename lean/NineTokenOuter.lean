import NineTokenReduction

/-!
The only external input in this part of the argument is the classification
below. The independent 4-sets used to eliminate the two rows are proved here.
-/

namespace NineToken

open Finset

/-- The three edges on 0,1,2 together with a matching on the remaining points. -/
def exceptional : Family := {{0, 1}, {0, 2}, {1, 2}, {3, 4}, {5, 6}, {7, 8}}

def Relabeling (G H : Family) : Prop :=
  ∃ σ : Equiv.Perm (Fin 9), G = H.image (Finset.image σ)

def ManyIndependent (G : Family) (k : ℕ) : Prop :=
  ∃ F : Family, F.card = k ∧ Uniform 4 F ∧ ∀ x ∈ F, ¬ Contains G x

theorem independent_relabel {G H : Family} {k : ℕ} (h : Relabeling G H)
    (h₀ : ManyIndependent H k) : ManyIndependent G k := by
  obtain ⟨σ, rfl⟩ := h
  obtain ⟨F, hk, hq, hi⟩ := h₀
  refine ⟨F.image (Finset.image σ), ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ (image_injective σ.injective), hk]
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    rw [card_image_of_injective _ σ.injective, hq y hy]
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    rintro ⟨e, he, hs⟩
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    exact hi y hy ⟨p, hp, (image_subset_image_iff σ.injective).mp hs⟩

theorem one_edge_independent {G : Family} (hg : Uniform 2 G) (h : G.card = 1) :
    ManyIndependent G 105 := by
  obtain ⟨p, rfl⟩ := card_eq_one.mp h
  have hp := hg p (mem_singleton_self _)
  refine ⟨((univ : Block).powersetCard 4).filter (fun x => ¬ p ⊆ x), ?_, ?_, ?_⟩
  · have h₁ := card_filter_powersetCard_subset p univ 4 (subset_univ p) (by omega)
    rw [card_fin, hp] at h₁
    have h₂ := card_filter_add_card_filter_not (s := (univ : Block).powersetCard 4) (p ⊆ ·)
    rw [h₁, card_powersetCard, card_fin] at h₂
    have h₃ : Nat.choose (9 - 2) (4 - 2) = 21 := by decide
    have h₄ : Nat.choose 9 4 = 126 := by decide
    rw [h₃, h₄] at h₂
    exact Nat.add_left_cancel (show 21 + _ = 21 + 105 from h₂)
  · intro x hx
    exact mem_powersetCard_univ.mp (mem_filter.mp hx).1
  · intro x hx
    rintro ⟨y, hy, hsub⟩
    rw [mem_singleton.mp hy] at hsub
    exact (mem_filter.mp hx).2 hsub

/-- Choose one point in each of the four components. -/
private def transversals : Family := {
  {0,3,5,7}, {0,3,5,8}, {0,3,6,7}, {0,3,6,8},
  {0,4,5,7}, {0,4,5,8}, {0,4,6,7}, {0,4,6,8},
  {1,3,5,7}, {1,3,5,8}, {1,3,6,7}, {1,3,6,8},
  {1,4,5,7}, {1,4,5,8}, {1,4,6,7}, {1,4,6,8},
  {2,3,5,7}, {2,3,5,8}, {2,3,6,7}, {2,3,6,8},
  {2,4,5,7}, {2,4,5,8}, {2,4,6,7}, {2,4,6,8}}

theorem exceptional_independent : ManyIndependent exceptional 24 := by
  refine ⟨transversals, ?_, ?_, ?_⟩
  · decide +kernel
  · unfold Uniform
    decide +kernel
  · unfold Contains
    decide +kernel

/-- This is a finite hypothesis, supplied in the written argument by the
    outer search. No assertion about the implementation is made here. -/
def OuterClassification : Prop :=
  ∀ Q G : Family, Uniform 4 Q → Uniform 2 G → Hits Q G →
    G.card ≤ 13 → 7 * Q.card + 12 * G.card ≤ 159 →
    (G.card = 1 ∧ 21 ≤ Q.card) ∨
    (G.card = 6 ∧ 12 ≤ Q.card ∧ Relabeling G exceptional)

theorem independent_bound {Q U G : Family} {k : ℕ} (h : Reduced Q U G)
    (tight : (missing U).card = Q.card) (many : ManyIndependent G k) : k ≤ Q.card := by
  obtain ⟨F, rfl, hq, hi⟩ := many
  exact card_le_card (fun x hx => independent_forced h tight (hq x hx) (hi x hx))

theorem exclude_outer (catalog : OuterClassification) {Q U G : Family} (h : Reduced Q U G)
    (cost : U.card + Q.card + G.card ≤ 44)
    (high : 369 ≤ 5 * (missing U).card + 12 * U.card) : False := by
  obtain ⟨bound, small⟩ := outer_budget h cost high
  have rows := catalog Q G h.quads h.pairs h.hits small bound
  obtain ⟨tight, sizes⟩ := outer_tight h cost high
    (rows.imp_right fun r => ⟨r.1, r.2.1⟩)
  rcases rows with ⟨hg, _⟩ | ⟨_, _, hr⟩
  · have := independent_bound h tight (one_edge_independent h.pairs hg)
    omega
  · have := independent_bound h tight (independent_relabel hr exceptional_independent)
    omega

end NineToken

#print axioms NineToken.independent_relabel
#print axioms NineToken.one_edge_independent
#print axioms NineToken.exceptional_independent
#print axioms NineToken.independent_bound
#print axioms NineToken.exclude_outer
