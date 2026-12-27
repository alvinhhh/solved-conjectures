import LinkedPath

/-! A rotation estimate for paths through a marked set. -/
namespace LinkedStar
open Finset
variable {α : Type*} [DecidableEq α]

/-- Allow an edge only when one endpoint is marked. -/
def Step (R : α → α → Prop) (Y : Finset α) (u v : α) : Prop :=
  R u v ∧ (u ∈ Y ∨ v ∈ Y)

variable {R : α → α → Prop} [DecidableRel R] {X Y P : Finset α} {a y : α}

/-- Rotation bound. K consists of the unmarked vertices adjacent to some
unused marked vertex. Every visit to K, except possibly the initial one,
costs a different marked non-neighbor of the last vertex. -/
theorem rotation_bound
    (sym : ∀ u v, R u v → R v u) (irr : ∀ u, ¬ R u u)
    (hd : Disjoint X Y) (p : Path (Step R Y) a P y)
    (hP : P ⊆ X ∪ Y) (hy : y ∈ Y)
    (hm : ∀ (Q : Finset α) (u : α), Path (Step R Y) a Q u →
      Q ⊆ X ∪ Y → u ∈ Y → (Q ∩ Y).card ≤ (P ∩ Y).card)
    (K : Finset α) (hk : K ⊆ X)
    (hadj : ∀ x ∈ K, ∃ u ∈ Y, u ∉ P ∧ R x u) :
    (X.filter (R y)).card + (Y.filter (R y)).card ≤
      (X \ K).card + (P ∩ Y).card := by
  let F := Y.filter fun u => ¬ R y u
  have hsym : ∀ u v, Step R Y u v → Step R Y v u :=
    fun u v h => ⟨sym _ _ h.1, h.2.symm⟩
  have more : ∀ u ∈ Y, u ∉ P → ∀ (Q : Finset α), Path (Step R Y) a (insert u Q) u →
      Q ⊆ X ∪ Y → P ⊆ Q → False := by
    intro u hu huP Q path hQ hsub
    have hc := hm (insert u Q) u path (insert_subset (mem_union_right X hu) hQ) hu
    have le := card_le_card (show insert u (P ∩ Y) ⊆ insert u Q ∩ Y from by
      rw [insert_inter_of_mem hu]
      exact insert_subset_insert u (inter_subset_inter hsub (Subset.refl _)))
    rw [card_insert_of_notMem (show u ∉ P ∩ Y from fun h => huP (mem_inter.mp h).1)] at le
    omega
  have covers : X.filter (R y) ⊆ (X \ K) ∪ (P ∩ K) := by
    intro x hx
    obtain ⟨hxX, hyx⟩ := mem_filter.mp hx
    by_cases hxK : x ∈ K
    · refine mem_union_right _ (mem_inter.mpr ⟨?_,hxK⟩)
      by_contra hn
      obtain ⟨u,hu,hnu,hxu⟩ := hadj x hxK
      have hnx : u ≠ x := fun h => Finset.disjoint_left.mp hd hxX (h ▸ hu)
      exact more u hu hnu (insert x P)
        ((p.next hn ⟨hyx, Or.inl hy⟩).next (by simp [hnx,hnu]) ⟨hxu, Or.inr hu⟩)
        (insert_subset (mem_union_left Y hxX) hP) (subset_insert _ _)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hxX,hxK⟩)
  have marks := p.count_pred K F (by
    intro A B u v q t hdis hAB huv hv
    obtain ⟨z, hz, hzp, hvz⟩ := hadj v hv
    have hu : u ∈ Y := huv.2.resolve_right (disjoint_left.mp hd (hk hv))
    refine mem_filter.mpr ⟨hu,?_⟩
    intro hyu
    have pq := q.join (t.rev hsym) hdis (show Step R Y u y from ⟨sym _ _ hyu,Or.inl hu⟩)
    rw [← hAB] at pq
    exact more z hz hzp P (pq.next hzp ⟨hvz,Or.inr hz⟩) hP (Subset.refl _))
  have half : Y.filter (R y) ⊆ (P ∩ Y).erase y := by
    intro z hz
    obtain ⟨hzY,hyz⟩ := mem_filter.mp hz
    refine mem_erase.mpr ⟨fun he => irr y (he ▸ hyz),mem_inter.mpr ⟨?_,hzY⟩⟩
    by_contra h
    exact more z hzY h P (p.next h ⟨hyz,Or.inl hy⟩) hP (Subset.refl _)
  have dis : Disjoint (Y.filter (R y)) (P.erase y ∩ F) := by
    refine disjoint_left.mpr ?_
    intro z h h'
    exact (mem_filter.mp (mem_inter.mp h').2).2 (mem_filter.mp h).2
  have total := card_le_card (show Y.filter (R y) ∪ (P.erase y ∩ F) ⊆ (P ∩ Y).erase y from by
    apply union_subset half
    intro z h
    obtain ⟨h₁,h₂⟩ := mem_inter.mp h
    exact mem_erase.mpr ⟨(mem_erase.mp h₁).1,
      mem_inter.mpr ⟨(mem_erase.mp h₁).2,(mem_filter.mp h₂).1⟩⟩)
  rw [card_union_of_disjoint dis, card_erase_of_mem (mem_inter.mpr ⟨p.finish,hy⟩)] at total
  have hp : 0 < (P ∩ Y).card := card_pos.mpr ⟨y,mem_inter.mpr ⟨p.finish,hy⟩⟩
  have hsum := (card_le_card covers).trans (card_union_le _ _)
  omega

#print axioms rotation_bound
end LinkedStar
