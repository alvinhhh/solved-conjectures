import OrderCore

namespace DigraphOrder
open Finset
variable {α : Type*} {D : α → α → Prop} {V : Finset α} {v : α}

/-- A short path can be recorded by a set with a single allowed exit. -/
def reaches (D : α → α → Prop) (V : Finset α) (v : α) (k : ℕ) (x : α) :=
  ∃ T ⊆ V, v ∈ T ∧ T.card ≤ k+1 ∧
    ∀ u ∈ T, u = x ∨ ∃ w ∈ T, D u w

private theorem next_reach {k : ℕ} {x y : α} (h : reaches D V v k x) (hy : y ∈ V)
    (edge : D x y) : reaches D V v (k+1) y := by
  classical
  obtain ⟨T,sub,hv,hk,go⟩ := h
  refine ⟨insert y T,insert_subset hy sub,mem_insert_of_mem hv,?_,?_⟩
  · exact (card_insert_le y T).trans (by omega)
  intro u hu
  rcases mem_insert.mp hu with he|ht
  · exact .inl he
  rcases go u ht with rfl|⟨w,hw,e⟩
  · exact .inr ⟨y,mem_insert_self _ _,edge⟩
  exact .inr ⟨w,mem_insert_of_mem hw,e⟩

private theorem spread (hv : v ∈ V)
    (hit : ∀ S ⊆ V, S.Nonempty → narrow D V S → ∃ x ∈ S, D x v)
    {k : ℕ} (bad : ¬ short D V k) :
    ∀ j ≤ k, ∃ S ⊆ V, v ∈ S ∧ 2*j+1 ≤ S.card ∧ ∀ x ∈ S, reaches D V v j x := by
  classical
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨{v}, singleton_subset_iff.mpr hv, mem_singleton_self _, by simp, ?_⟩
    intro x hx
    refine ⟨{v},singleton_subset_iff.mpr hv,mem_singleton_self _,by simp,?_⟩
    exact fun _ hu => Or.inl ((mem_singleton.mp hu).trans (mem_singleton.mp hx).symm)
  | succ j ih =>
    intro hk
    obtain ⟨S,sub,vs,lo,paths⟩ := ih (by omega)
    have wide : ¬ narrow D V S := by
      intro hn
      obtain ⟨x,hx,ex⟩ := hit S sub ⟨v,vs⟩ hn
      obtain ⟨T,ts,vt,sz,rule⟩ := paths x hx
      refine bad ⟨T,ts,⟨v,vt⟩,?_,sz.trans hk⟩
      intro u hu
      rcases rule u hu with rfl|hnext
      · exact ⟨v,vt,ex⟩
      exact hnext
    unfold narrow at wide
    push Not at wide
    obtain ⟨x,hx,a,ha,exa,na,_⟩ := wide v
    obtain ⟨y,hy,b,hb,eyb,nb,ne⟩ := wide a
    refine ⟨insert b (insert a S), insert_subset hb (insert_subset ha sub),
      mem_insert_of_mem (mem_insert_of_mem vs), ?_, ?_⟩
    · rw [card_insert_of_notMem (by simp [ne,nb]),card_insert_of_notMem na]
      omega
    intro z hz
    rcases mem_insert.mp hz with rfl|hst
    · exact next_reach (paths y hy) hb eyb
    rcases mem_insert.mp hst with rfl|hs
    · exact next_reach (paths x hx) ha exa
    obtain ⟨T,ht,vt,sz,rule⟩ := paths z hs
    exact ⟨T,ht,vt,by omega,rule⟩

/-- The out-degree-two short-cycle bound in live-set form. -/
theorem half (h : two D V) (ne : V.Nonempty) : short D V ((V.card+1)/2) := by
  by_contra bad
  obtain ⟨v,hv,hit⟩ := pivot h ne bad
  obtain ⟨S,sub,_,lo,_⟩ := spread hv hit bad _ le_rfl
  have := card_le_card sub
  omega

end DigraphOrder

#print axioms DigraphOrder.reaches
#print axioms DigraphOrder.half
