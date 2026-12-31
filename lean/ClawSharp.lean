import ClawCycle

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section
namespace ClawStars
open Finset
open scoped Classical

namespace Cycle

variable {m s : ℕ} {A S T : Finset (Vertex m s)} {d : ℕ}

theorem transversal (sz : #A = m+1) (ind : (graph m s).Independent A) :
    ∃ b, ∀ i, (i,b) ∈ A := by
  have inj : Set.InjOn (Prod.fst : Vertex m s → Fin (m+1)) ↑A := by
    intro x hx y hy e
    by_contra ne
    exact ind _ hx _ hy (same e.symm ne)
  have full : A.image Prod.fst = univ := by
    apply (card_eq_iff_eq_univ _).mp
    rw [card_image_of_injOn inj,sz,Fintype.card_fin]
  have each (i : Fin (m+1)) : ∃ b, (i,b) ∈ A := by
    obtain ⟨⟨a,b⟩,ha,h⟩ := mem_image.mp (show i ∈ A.image Prod.fst by rw [full]; exact mem_univ _)
    change a = i at h
    subst a
    exact ⟨_,ha⟩
  let g := fun i ↦ (each i).choose
  have sel (i) : (i,g i) ∈ A := (each i).choose_spec
  have step (i) : g i ≤ g (finRotate _ i) := by
    by_contra! lower
    exact ind _ (sel i) _ (sel (finRotate _ i)) (adjacent.mpr (Or.inr (Or.inr ⟨rfl,lower⟩)))
  have mono : Monotone g := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have eq : finRotate _ i.castSucc = i.succ := finRotate_of_lt i.isLt
    exact eq ▸ step i.castSucc
  have wrap := step (Fin.last m)
  rw [finRotate_last] at wrap
  refine ⟨g 0,fun i ↦ ?_⟩
  have eq : g i = g 0 := le_antisymm ((mono (Fin.le_last i)).trans wrap) (mono (Fin.zero_le _))
  exact eq ▸ sel i

theorem complex_iff : S ∈ (graph m s).complex (m+1) ↔ ∀ b, ∃ i, (i,b) ∉ S := by
  rw [mem_complex]
  constructor
  · intro hs b
    by_contra! all
    let e : Fin (m+1) ↪ Vertex m s := ⟨fun i ↦ (i,b),fun _ _ h ↦ congrArg Prod.fst h⟩
    apply hs
    refine ⟨univ.map e,?_,?_,?_⟩
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      exact all i
    · rw [card_map,card_univ,Fintype.card_fin]
    intro x hx y hy edge
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := mem_map.mp hy
    exact col_ne edge rfl
  rintro miss ⟨A,sub,sz,ind⟩
  obtain ⟨b,hb⟩ := transversal sz ind
  obtain ⟨i,hi⟩ := miss b
  exact hi (sub (hb i))

theorem large_free (free : Free ((graph m s).complex (m+1)) S T) :
    (s+1)*m ≤ #S := by
  have at_most (b : Fin (s+1)) : ∃ i, ∀ j, (j,b) ∉ S → j = i := by
    obtain ⟨i,hi⟩ := complex_iff.mp free.top b
    refine ⟨i,fun j hj ↦ ?_⟩
    by_contra ne
    have bigger : insert (i,b) S ∈ (graph m s).complex (m+1) := by
      apply complex_iff.mpr
      intro c
      by_cases e : c = b
      · subst c
        exact ⟨j,fun h ↦ (mem_insert.mp h).elim (fun t ↦ ne (congrArg Prod.fst t)) hj⟩
      obtain ⟨a,ha⟩ := complex_iff.mp free.face c
      exact ⟨a,fun h ↦ (mem_insert.mp h).elim (fun t ↦ e (congrArg Prod.snd t)) ha⟩
    exact hi (free.greatest _ bigger (subset_insert _ _) (mem_insert_self _ _))
  have inj : Set.InjOn (Prod.snd : Vertex m s → Fin (s+1)) ↑(univ \ S) := by
    rintro ⟨i,a⟩ hi ⟨j,b⟩ hj h
    change a = b at h
    subst b
    obtain ⟨k,hk⟩ := at_most a
    exact Prod.ext ((hk _ (mem_sdiff.mp hi).2).trans (hk _ (mem_sdiff.mp hj).2).symm) rfl
  have cap := card_le_univ ((univ \ S).image Prod.snd)
  rw [card_image_of_injOn inj,Fintype.card_fin] at cap
  have all := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.mul_comm (m+1),
    Nat.mul_add,Nat.mul_one] at all
  omega

theorem lower (h : Collapses d ((graph m s).complex (m+1))) : (s+1)*m ≤ d := by
  have zero : (∅ : Finset (Vertex m s)) ∈ (graph m s).complex (m+1) :=
    complex_iff.mpr fun _ ↦ ⟨0,notMem_empty _⟩
  generalize he : (graph m s).complex (m+1) = K at h
  cases h with
  | empty => exact (notMem_empty _ (he ▸ zero)).elim
  | step size f _ => exact (large_free (he.symm ▸ f)).trans size

/-- The upper bound is attained for every positive order and even degree cap. -/
theorem sharp (m s d : ℕ) :
    (graph m s).ClawFree ∧ (graph m s).Bounded (2*s) ∧
      (Collapses d ((graph m s).complex (m+1)) ↔ (s+1)*m ≤ d) := by
  refine ⟨claw_free _ _,bounded _ _,lower,fun h ↦ ?_⟩
  exact (claw_free_even (claw_free _ _) (bounded _ _) (m+1)).mono h

end Cycle

end ClawStars
end
