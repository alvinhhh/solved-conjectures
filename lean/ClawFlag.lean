import ClawPhase

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section
namespace ClawStars
open Finset
open scoped Classical

variable {V : Type*} {K : Family V} {s U : Finset V} {v w : V} {d : ℕ}

theorem missing_pair (closed : DownClosed K) (p : Narrow K s ∅)
    (hs : s ∈ K) (bad : s ∪ U ∉ K) :
    ∃ v ∈ U, ∃ w ∈ U, insert w (insert v s) ∉ K := by
  obtain ⟨Y,yu,hy,small⟩ := p (s ∪ U) subset_union_left bad
  rw [union_empty] at small
  have vu : Y \ s ⊆ U := by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    exact (mem_union.mp (yu a)).resolve_left b
  have notIn : ∀ T ∈ K, s ⊆ T → Y \ s ⊆ T → False := by
    intro T ht st yt
    apply hy
    apply closed T ht
    intro x hx
    by_cases h : x ∈ s
    · exact st h
    exact yt (mem_sdiff.mpr ⟨hx,h⟩)
  have pos : 0 < #(Y \ s) := by
    by_contra! zero
    have h := card_eq_zero.mp (Nat.eq_zero_of_le_zero zero)
    exact notIn _ hs Subset.rfl (h ▸ empty_subset _)
  by_cases h : #(Y \ s) = 1
  · obtain ⟨a,ha⟩ := card_eq_one.mp h
    have au : a ∈ U := vu (by rw [ha]; simp)
    refine ⟨a,au,a,au,?_⟩
    rw [insert_idem]
    intro t
    exact notIn _ t (subset_insert _ _) (by rw [ha]; simp)
  obtain ⟨a,b,_,hab⟩ := card_eq_two.mp (show #(Y \ s) = 2 by omega)
  refine ⟨a,vu (by rw [hab]; simp),b,vu (by rw [hab]; simp),?_⟩
  intro t
  apply notIn _ t ((subset_insert _ _).trans (subset_insert _ _))
  rw [hab]
  intro x hx
  rcases mem_insert.mp hx with ha|hb
  · exact mem_insert_of_mem (mem_insert.mpr (Or.inl ha))
  · exact mem_insert.mpr (Or.inl (mem_singleton.mp hb))

theorem Cover.takePair (cap : Cover K s U) (closed : DownClosed K)
    (bad : insert w (insert v s) ∉ K) :
    Cover K (insert v s) ((U.erase v).erase w) := by
  intro X hx tx a ha
  have sx := (subset_insert v s).trans tx
  have aw : a ≠ w := fun h ↦ bad (closed X hx _ (insert_subset (h ▸ ha) tx))
  by_cases av : a = v
  · exact mem_union_left _ (mem_insert.mpr (Or.inl av))
  rcases mem_union.mp (cap _ hx sx ha) with h|h
  · exact mem_union_left _ (mem_insert_of_mem h)
  exact mem_union_right _ (mem_erase.mpr ⟨aw,mem_erase.mpr ⟨av,h⟩⟩)

theorem peel_flag (closed : DownClosed K) (cap : Cover K s U)
    (p : Narrow K s ∅) (cost : 2 * #s + #U ≤ 2 * d + 1) : Peel K s d := by
  induction U using Finset.strongInductionOn generalizing K s with
  | _ U ih =>
    by_cases hs : s ∈ K
    · by_cases top : s ∪ U ∈ K
      · exact peel_top cap hs top (by omega)
      obtain ⟨v,hv,w,hw,bad⟩ := missing_pair closed p hs top
      apply peel_split (v:=v)
      · by_cases h : w = v
        · subst w
          rw [insert_idem] at bad
          exact peel_absent closed bad
        have card1 := card_erase_add_one hv
        have card2 := card_erase_add_one (mem_erase.mpr ⟨h,hw⟩)
        have sub : (U.erase v).erase w ⊆ U := (erase_subset _ _).trans (erase_subset _ _)
        have ss : (U.erase v).erase w ⊂ U :=
          ⟨sub,fun z ↦ (notMem_erase w _) (z hw)⟩
        refine ih _ ss closed (cap.takePair closed bad) (p.take ?_) ?_
        · simpa only [union_empty] using (subset_insert v s)
        have card3 := card_insert_le v s
        omega
      · have cu := card_erase_add_one hv
        exact ih _ (erase_ssubset hv) (closed.remove _)
          (cap.skip (insert_erase_subset v U)) (p.skip (empty_subset _)) (by omega)
    exact peel_absent closed hs

end ClawStars
end
