import WheelBuild

/-! Keep one template per shift class. Each one has a missing block at
phase p-1, yet all phase windows one letter shorter occur in the input. -/
noncomputable section
namespace RationalPower.Wheels
open Balance Circuits Finset
open scoped Classical

variable {α : Type*} [LinearOrder α] {w : ℕ → α} {n : ℕ}
  {u v : Template α} {y : List α} {S : Finset (Template α)}

theorem Fits.transfer (hu : Good w n u) (hv : Good w n v) (fit : Fits y u)
    (h : ¬ Apart u.2 v.2) : Fits y v := by
  unfold Apart at h
  push Not at h
  obtain ⟨a,b,same⟩ := h
  obtain ⟨len,s,hs⟩ := fit
  have le := hv.basic.compare same hu.basic.pos hu.basic.per
  obtain ⟨i,hi⟩ := hu.basic.forward same s
  exact ⟨by omega,i,hs.trans ((block_agree _ _ _ _ _).mpr (fun d _ => hi d))⟩

structure Family (w : ℕ → α) (n : ℕ) (S : Finset (Template α)) : Prop where
  ok : ∀ u ∈ S, Good w n u
  diff : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Apart u.2 v.2

theorem collect (Y : Finset (List α)) (sub : Y ⊆ below w n (n+1)) :
    ∃ S : Finset (Template α), Family w n S ∧ ∀ y ∈ Y, ∃ u ∈ S, Fits y u := by
  induction Y using Finset.induction_on with
  | empty => exact ⟨∅,⟨by simp,by simp⟩,by simp⟩
  | @insert y Y _ ih =>
    obtain ⟨S,hS,hc⟩ := ih ((subset_insert _ _).trans sub)
    by_cases dup : ∃ u ∈ S, Fits y u
    · refine ⟨S,hS,?_⟩
      intro z hz
      rcases mem_insert.mp hz with rfl|old
      · exact dup
      exact hc _ old
    obtain ⟨u,hu,fit⟩ := represent (sub (mem_insert_self y Y))
    have unique (v : Template α) (hv : v ∈ S) : Apart u.2 v.2 := by
      by_contra h
      exact dup ⟨v,hv,fit.transfer hu (hS.ok _ hv) h⟩
    refine ⟨insert u S,⟨?_,?_⟩,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | old
      · exact hu
      exact hS.ok _ old
    · intro a ha b hb ne
      rcases mem_insert.mp ha with rfl|haS <;> rcases mem_insert.mp hb with rfl|hbS
      · exact (ne rfl).elim
      · exact unique _ hbS
      · exact (unique _ haS).rev
      exact hS.diff _ haS _ hbS ne
    · intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact ⟨u,mem_insert_self _ _,fit⟩
      obtain ⟨v,hv,h⟩ := hc _ hz
      exact ⟨v,mem_insert_of_mem hv,h⟩

theorem covered (w : ℕ → α) (n : ℕ) :
    ∃ S : Finset (Template α), Family w n S ∧ Covers w n S.toList := by
  obtain ⟨S,hS,hc⟩ := collect (below w n (n+1)) (Subset.refl _)
  refine ⟨S,hS,fun u hu => (hS.ok _ (mem_toList.mp hu)).absent,?_⟩
  intro y hy
  obtain ⟨u,hu,len,s,hs⟩ := hc y hy
  have per := (hS.ok u hu).basic
  exact ⟨u,mem_toList.mpr hu,s%u.1.1,Nat.mod_lt _ per.pos,len,
    hs.trans ((block_agree _ _ _ _ _).mpr (fun d _ => per.per.reduce per.pos s d))⟩

end RationalPower.Wheels

#print axioms RationalPower.Wheels.Fits.transfer
#print axioms RationalPower.Wheels.Family
#print axioms RationalPower.Wheels.collect
#print axioms RationalPower.Wheels.covered
