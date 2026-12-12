import NestedNearest
import Mathlib.Data.Finset.Powerset

/-! Preserve a whole hierarchy of restrictions in one metric update. -/
noncomputable section
namespace ReplacementPF.Nested
open Finset
open scoped Classical

variable {X Y I : Type} {L R j q D t m : ℕ}


abbrev Tree (d : Metric X) (R n : ℕ) (Q : Finset X) :=
  CopyTree d.d R (fun _ _ => True) n Q

variable {d f : Metric X} {e : Metric I} {a : I → X} {Q : Finset X}

theorem Join.keep (p : Join d f e a) (s : Spread d e a D R)
    (b : Bound d D Q) (tree : Tree d R j Q) : Tree f R j Q := by
  induction j generalizing Q with
  | zero =>
    rw [Tree,CopyTree] at tree ⊢
    obtain ⟨ne,ev,u,x,y,h,n,g⟩ := tree
    exact ⟨ne,ev,p.old_unique s b u,x,y,h,n,by have := p.old x y; have := f.pos n; omega⟩
  | succ j ih =>
    rw [Tree,CopyTree] at tree ⊢
    obtain ⟨ne,ev,u,inside⟩ := tree
    refine ⟨ne,ev,p.old_unique s b u,?_⟩
    intro A sub card
    obtain ⟨T,t,h,k⟩ := inside A sub card
    have st := h.trans sub
    exact ⟨T,t,h,ih (fun x hx y hy => b _ (st hx) _ (st hy)) k⟩

theorem Join.copy (p : Join d f e a) (s : Spread d e a D R)
    {S : Finset I} (tree : Tree e R j S) : Tree f R j (S.image a) := by
  induction j generalizing S with
  | zero =>
    rw [Tree,CopyTree] at tree ⊢
    obtain ⟨ne,ev,u,x,y,h,n,g⟩ := tree
    exact ⟨ne.image _,by rwa [card_image_of_injective _ s.inj],p.new_unique s u,
      a x,a y,by simp [h],fun eq => n (s.inj eq),(p.iso s _ _).trans g⟩
  | succ j ih =>
    rw [Tree,CopyTree] at tree ⊢
    obtain ⟨ne,ev,u,inside⟩ := tree
    refine ⟨ne.image _,by rwa [card_image_of_injective _ s.inj],p.new_unique s u,?_⟩
    intro A sub card
    let B := S.filter (fun x => a x ∈ A)
    have bi : B ⊆ S := filter_subset _ _
    have eq : B.image a = A := by
      apply Subset.antisymm
      · intro z hz
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
        exact (mem_filter.mp hi).2
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (sub hz)
      exact mem_image_of_mem a (mem_filter.mpr ⟨hi,hz⟩)
    rw [← eq,card_image_of_injective _ s.inj,card_image_of_injective _ s.inj] at card
    obtain ⟨T,⟨_,proper,tn,te⟩,tb,k⟩ := inside B bi card
    refine ⟨T.image a,⟨trivial,?_,tn.image _,by rwa [card_image_of_injective _ s.inj]⟩,
      eq ▸ image_mono a tb,ih k⟩
    exact ⟨image_mono a proper.1,fun h => (card_lt_card proper).not_ge
      (by simpa only [card_image_of_injective _ s.inj] using card_le_card h)⟩

theorem Join.small (p : Join d f e a) (s : Spread d e a D R) (S : Finset I) :
    Bound f D (S.image a) := by
  intro x hx y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  exact (p.iso s _ _).trans_le (s.size i j)

theorem Metric.unique (d : Metric X) [Fintype X] (R : ℕ) : UniqueShortMin d.d R univ := by
  intro x u v _ _ _ least eq
  have h := least x (mem_univ _)
  rw [d.self] at h
  have ueq : x = u := Classical.byContradiction (fun n => (d.pos n).not_ge h)
  have veq : x = v := Classical.byContradiction (fun n => (d.pos n).not_ge (eq.trans_le h))
  exact veq.symm.trans ueq

end ReplacementPF.Nested

#print axioms ReplacementPF.Nested.Tree
#print axioms ReplacementPF.Nested.Join.keep
#print axioms ReplacementPF.Nested.Join.copy
#print axioms ReplacementPF.Nested.Join.small
#print axioms ReplacementPF.Nested.Metric.unique
