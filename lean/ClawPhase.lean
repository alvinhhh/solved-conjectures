import ClawFamily

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section
namespace ClawStars
open Finset
open scoped Classical

variable {V : Type*} {K : Family V} {s B U T : Finset V} {v w : V} {d : ℕ}

/-- It suffices to collapse the part above s, given a collapse of its complement. -/
def Peel (K : Family V) (s : Finset V) (d : ℕ) : Prop :=
  Collapses d (removeStar K s) → Collapses d K

def Cover (K : Family V) (s W : Finset V) : Prop :=
  ∀ T ∈ K, s ⊆ T → T ⊆ s ∪ W

/-- Every obstruction extending s has a witness using at most two
    points outside the distinguished ground set s ∪ B. -/
def Narrow (K : Family V) (s B : Finset V) : Prop :=
  ∀ X : Finset V, s ⊆ X → X ∉ K → ∃ Y ⊆ X, Y ∉ K ∧ #(Y \ (s ∪ B)) ≤ 2

theorem peel_absent (closed : DownClosed K) (hs : s ∉ K) : Peel K s d := by
  have same : removeStar K s = K := by
    ext X
    rw [mem_removeStar]
    exact ⟨And.left, fun h ↦ ⟨h,fun st ↦ hs (closed X h s st)⟩⟩
  unfold Peel
  rw [same]
  exact id

theorem peel_split (pos : Peel K (insert v s) d)
    (neg : Peel (removeStar K (insert v s)) s d) : Peel K s d := by
  have same : removeStar (removeStar K (insert v s)) s = removeStar K s := by
    ext X
    rw [mem_removeStar,mem_removeStar,mem_removeStar]
    exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,fun p ↦ h.2 ((subset_insert v s).trans p)⟩,h.2⟩⟩
  intro rest
  apply pos
  apply neg
  rw [same]
  exact rest

theorem peel_top (cap : Cover K s U) (hs : s ∈ K) (top : s ∪ U ∈ K)
    (size : #s ≤ d) : Peel K s d := by
  exact fun rest ↦ .step size ⟨hs,top,subset_union_left,cap⟩ rest

theorem Narrow.take (p : Narrow K s B) {D : Finset V}
    (inc : s ∪ B ⊆ insert v s ∪ D) : Narrow K (insert v s) D := by
  intro X sub hx
  obtain ⟨Y,yx,hy,small⟩ := p X ((subset_insert v s).trans sub) hx
  refine ⟨Y,yx,hy,(card_le_card ?_).trans small⟩
  intro a ha
  obtain ⟨ay,na⟩ := mem_sdiff.mp ha
  exact mem_sdiff.mpr ⟨ay,fun h ↦ na (inc h)⟩

theorem Narrow.skip (p : Narrow K s B) {D : Finset V}
    (inc : B ⊆ insert v D) : Narrow (removeStar K (insert v s)) s D := by
  intro X sub hx
  by_cases vx : v ∈ X
  · refine ⟨insert v s,insert_subset vx sub,fun h ↦ (mem_removeStar.mp h).2 Subset.rfl,?_⟩
    have small : insert v s \ (s ∪ D) ⊆ {v} := by
      intro a ha
      obtain ⟨h,n⟩ := mem_sdiff.mp ha
      rcases mem_insert.mp h with h|h
      · exact mem_singleton.mpr h
      · exact (n (mem_union_left _ h)).elim
    exact (card_le_card small).trans (by simp)
  · have bad : X ∉ K := fun h ↦ hx (mem_removeStar.mpr ⟨h,fun a ↦ vx (a (mem_insert_self v s))⟩)
    obtain ⟨Y,yx,hy,small⟩ := p X sub bad
    refine ⟨Y,yx,fun h ↦ hy (mem_removeStar.mp h).1,(card_le_card ?_).trans small⟩
    intro a ha
    obtain ⟨ay,na⟩ := mem_sdiff.mp ha
    refine mem_sdiff.mpr ⟨ay,?_⟩
    intro h
    rcases mem_union.mp h with h|h
    · exact na (mem_union_left _ h)
    rcases mem_insert.mp (inc h) with rfl|h
    · exact vx (yx ay)
    exact na (mem_union_right _ h)

theorem Cover.skip (p : Cover K s U) {D : Finset V}
    (inc : U ⊆ insert v D) : Cover (removeStar K (insert v s)) s D := by
  intro X hx sx a ha
  obtain ⟨h,n⟩ := mem_removeStar.mp hx
  rcases mem_union.mp (p X h sx ha) with h|h
  · exact mem_union_left _ h
  rcases mem_insert.mp (inc h) with rfl|h
  · exact (n (insert_subset ha sx)).elim
  exact mem_union_right _ h

end ClawStars
end
