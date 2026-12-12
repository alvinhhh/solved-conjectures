import NestedForce

/-! Keep the full population history while deleting any chosen target voter. -/
noncomputable section
namespace ReplacementPF.Nested
open Finset
open scoped Classical

variable {X Y I : Type} {L R j q D t m : ℕ}


variable [Fintype X] [Fintype I] {r : ℕ}
  {d : Metric X} {f : Metric (Site X I)} {P : Rule (Site X I)}
  {Q T B C : Finset X} {A : Finset (I × Bool)} {l : List (Finset (Site X I))}

abbrev quotaK (X I : Type) [Fintype X] [Fintype I] := Fintype.card I + Fintype.card X / 2
abbrev State (X I : Type) [Fintype X] [Fintype I] :=
  RemoteState (univ : Finset I) (Fintype.card X)

def Realized (P : Rule (Site X I)) (Q C : Finset X) :=
  ∃ (A : Finset (I × Bool)) (l : List (Finset (Site X I))) (s : State X I),
    History (quotaK X I) (population Q A) l ∧
    s.active = A ∧ s.invariant ∧ A.card + Q.card = Fintype.card X ∧
    s.occupied = used (P (population Q A) l) ∧
    C = targetsIn (P (population Q A) l) ∧ s.targetSlots = C.card

theorem pick_side (s : State X I) (enough : Fintype.card X / 2 < Fintype.card I)
    (inv : s.invariant) : ∃ p, s.Pick p := by
  by_cases h : ∃ p, s.pending p
  · obtain ⟨p,hp⟩ := h
    exact ⟨p,mem_univ _,hp.1,fun x hx => inv x p hx hp⟩
  have less : s.occupied.card < (univ : Finset (I × Bool)).card := by
    have bud := s.budget
    rw [card_univ] at bud
    rw [card_univ,Fintype.card_prod,Fintype.card_bool]
    omega
  obtain ⟨p,_,n⟩ := exists_mem_notMem_of_card_lt_card less
  exact ⟨p,mem_univ _,n,fun x hx => (h ⟨x,hx⟩).elim⟩

theorem Realized.bound (v : Realized P Q C) (even : Fintype.card X % 2 = 0)
    (ev : Q.card % 2 = 0) : C.card * 2 ≤ Q.card := by
  obtain ⟨A,_,s,_,sa,inv,size,_,_,sc⟩ := v
  have b := s.target_bound inv (by rw [sa]; omega)
  rw [sa,sc] at b
  omega

theorem Realized.visible (v : Realized P Q C) (win : Wins f r (quotaK X I) P) :
    ∃ A E, C = targetsIn E ∧ PairTest f r (population Q A) E := by
  obtain ⟨A,l,s,h,_,_,_,_,c,_⟩ := v
  exact ⟨A,_,c,(win _ _ h).2.1⟩

variable (a : Scale d f r R L) (win : Wins f r (quotaK X I) P)
include a win

theorem describe (h : History (quotaK X I) (population Q A) l) :
    ∃ s : State X I, s.active = A ∧ s.occupied = used (P (population Q A) l) ∧
      s.targetSlots = (targetsIn (P (population Q A) l)).card := by
  obtain ⟨cnt,test,_⟩ := win _ _ h
  let U := P (population Q A) l
  have hbud := RemoteState.projection_budget (project U)
  refine ⟨⟨used U,A,(targetsIn U).card,fun _ _ => mem_univ _,a.served test,
    fun p _ => a.covered test p,?_⟩,rfl,rfl,rfl⟩
  rw [card_univ]
  exact (Nat.add_le_add_left (target_size U) _).trans (hbud.trans_eq cnt)

theorem first (ev : Fintype.card X % 2 = 0) : ∃ C, Realized P univ C := by
  have h : History (quotaK X I) (population (univ : Finset X) (∅ : Finset (I × Bool))) [] :=
    .start (initial_count ev)
  obtain ⟨s,sa,so,st⟩ := describe a win h
  exact ⟨_,∅,[],s,h,sa,s.initial sa,by simp,so,rfl,st⟩

variable (enough : Fintype.card X / 2 < Fintype.card I)
include enough

theorem Realized.remove (v : Realized P Q C) {x : X} (hx : x ∈ Q) :
    ∃ E ⊆ C, Realized P (Q.erase x) E := by
  obtain ⟨A,l,s,h,sa,inv,size,so,c,_⟩ := v
  obtain ⟨p,pick⟩ := pick_side s enough inv
  have vac : p ∉ A := sa ▸ pick.fresh
  have sw := swap_remote hx vac
  have h' := History.next h sw
  obtain ⟨z,za,zo,zt⟩ := describe a win h'
  obtain ⟨cnt,_,step⟩ := win _ _ h
  have proj := project (P (population Q A) l)
  have proj' := project (P (population (Q.erase x) (insert p A)) (population Q A :: l))
  rw [← so] at proj
  rw [← zo] at proj'
  let : DecidableEq (Site X I) := fun x y => Classical.propDecidable (x = y)
  obtain ⟨_,sub,new,_⟩ := pick.exchange z (by rw [sa,za]) proj proj'
    (cnt.trans (win _ _ h').1.symm) (step _ sw)
  subst C
  refine ⟨_,targets_shrink sub,insert p A,_,z,h',za,new,?_,zo,rfl,zt⟩
  rw [card_insert_of_notMem vac,card_erase_of_mem hx]
  have := (show 0 < Q.card from card_pos.mpr ⟨x,hx⟩)
  omega

theorem Realized.reduce (v : Realized P Q C) (sub : T ⊆ Q) :
    ∃ E ⊆ C, Realized P T E := by
  induction Q using Finset.strongInductionOn generalizing C with
  | _ Q ih =>
    by_cases e : Q ⊆ T
    · exact ⟨C,Subset.refl _,(Subset.antisymm e sub : Q = T) ▸ v⟩
    obtain ⟨x,hx,ht⟩ := not_subset.mp e
    obtain ⟨E,s,w⟩ := v.remove a win enough hx
    have small : T ⊆ Q.erase x := fun y hy => mem_erase.mpr ⟨by rintro rfl; exact ht hy,sub hy⟩
    obtain ⟨F,r,z⟩ := ih _ (erase_ssubset hx) w small
    exact ⟨F,r.trans s,z⟩

end ReplacementPF.Nested

#print axioms ReplacementPF.Nested.quotaK
#print axioms ReplacementPF.Nested.State
#print axioms ReplacementPF.Nested.Realized
#print axioms ReplacementPF.Nested.pick_side
#print axioms ReplacementPF.Nested.Realized.bound
#print axioms ReplacementPF.Nested.Realized.visible
#print axioms ReplacementPF.Nested.describe
#print axioms ReplacementPF.Nested.first
#print axioms ReplacementPF.Nested.Realized.remove
#print axioms ReplacementPF.Nested.Realized.reduce
