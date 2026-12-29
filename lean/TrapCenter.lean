import TrapGame
import TrapCenterMath

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000

noncomputable section
namespace RootGame
open Finset

variable {V : Type*} [DecidableEq V] {g : V → V → Prop} {w : V → ℝ}
    {A B C S : Finset V} {x : V}

omit [DecidableEq V] in
theorem joined_empty (g : V → V → Prop) : Joined g ∅ := by
  intro _ _ i hi
  simp at hi

theorem triple_lottery (ja : Joined g A) (jb : Joined g B) (jc : Joined g C)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (ha : 0 < mass w A) (hb : 0 < mass w B) (hc : 0 < mass w C) :
    Lottery g w (2 / (1/mass w A + 1/mass w B + 1/mass w C)) := by
  let Z := 1/mass w A + 1/mass w B + 1/mass w C
  have zp : 0 < Z := by unfold Z; positivity
  let p (U : Finset V) := 1/mass w U / Z
  have key (U : Finset V) (h : 0 < mass w U) : p U * mass w U = 1/Z := by
    unfold p
    field_simp
  refine ⟨![A,B,C,∅], ![p A,p B,p C,0], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ja
    · exact jb
    · exact jc
    · exact joined_empty _
  · intro i
    have nn : ∀ U, 0 < mass w U → 0 ≤ p U :=
      fun U h ↦ div_nonneg (one_div_pos.mpr h).le zp.le
    fin_cases i
    · exact nn A ha
    · exact nn B hb
    · exact nn C hc
    · exact le_rfl
  · rw [Fin.sum_univ_four]
    change p A + p B + p C + 0 = 1
    unfold p
    rw [add_zero, ← add_div, ← add_div]
    exact div_self zp.ne'
  intro t
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  change mark t A + mark t B + mark t C + mark t ∅ ≤ 2 ∧
    2/Z ≤ p A * mass w A * (1-mark t A) + p B * mass w B * (1-mark t B)
      + p C * mass w C * (1-mark t C) + 0 * mass w ∅ * (1-mark t ∅)
  have count : mark t A + mark t B + mark t C ≤ 1 := by
    by_cases ta : t ∈ A
    · rw [hit ta, miss (disjoint_left.mp ab ta), miss (disjoint_left.mp ac ta)]
      norm_num
    by_cases tb : t ∈ B
    · rw [miss ta, hit tb, miss (disjoint_left.mp bc tb)]
      norm_num
    rw [miss ta, miss tb,zero_add,zero_add]
    exact (mark_bounds t C).2
  rw [miss (notMem_empty t), key A ha,key B hb,key C hc]
  refine ⟨by linarith only [count], ?_⟩
  rw [zero_mul,zero_mul,add_zero]
  have h : 2/Z = 2*(1/Z) := by ring
  rw [h]
  linarith only [mul_le_mul_of_nonneg_left count (one_div_pos.mpr zp).le]

variable [Fintype V]

structure Wing (g : V → V → Prop) (x : V) (A : Finset V) : Prop where
  j : Joined g A
  out : x ∉ A
  shut : Anchored g univ x A

omit [DecidableEq V] in
theorem wing_max (sym : ∀ ⦃i j⦄, g i j → g j i) (hw : ∀ i, 0 ≤ w i) (x : V) :
    ∃ A, Wing g x A ∧ ∀ S, Joined g S → x ∉ S → mass w S ≤ mass w A := by
  classical
  let F := (univ : Finset (Finset V)).filter (Wing g x)
  have h : ∅ ∈ F := mem_filter.mpr ⟨mem_univ _,joined_empty _,notMem_empty _,
    by intro v hv; simp at hv⟩
  obtain ⟨A,ha,top⟩ := exists_max_image F (mass w) ⟨_,h⟩
  refine ⟨A,(mem_filter.mp ha).2,?_⟩
  intro S j no
  obtain ⟨B,_,sub,n,jb,anchor⟩ := extend_piece sym j (subset_univ _) no
  exact (mono_mass hw sub).trans (top B (mem_filter.mpr ⟨mem_univ _,jb,n,anchor⟩))

theorem Wing.complement (a : Wing g x A)
    (sym : ∀ ⦃i j⦄, g i j → g j i) (hg : Joined g univ) : Joined g (univ \ A) :=
  anchor_remainder sym hg a.shut

theorem Wing.union_closed (a : Wing g x A) (b : Wing g x B) :
    Anchored g univ x (A ∪ B) := by
  intro i hi j hj e
  rcases mem_union.mp hi with h | h
  · exact (a.shut i h j hj e).imp_left (fun u ↦ mem_union_left B u)
  · exact (b.shut i h j hj e).imp_left (fun u ↦ mem_union_right A u)

theorem center_uniform (hw : ∀ i, 0 ≤ w i) (total : mass w univ = 1)
    (ha : mass w A ≤ 1/2)
    (top : ∀ S, Joined g S → x ∉ S → mass w S ≤ mass w A) :
    Defense g w (lim (mass w A)) := by
  have hp := positive_mass hw A
  obtain ⟨np,nu,_,_,_⟩ := neat_props hp ha
  have r : Raw (fun S ↦ neat (mass w A) * mass w S + (1-neat (mass w A))*mark x S) :=
    ((Raw.weight hw).scale np).add ((Raw.dot x).scale (sub_nonneg.mpr nu))
  refine r.yields ?_ ?_
  · rw [hit (mem_univ x),total]
    ring
  · intro S j
    apply neat_cap hp ha (positive_mass hw S) (mark_bounds x S).1
    by_cases hx : x ∈ S
    · exact Or.inr (hit hx)
    · exact Or.inl (top S j hx)

theorem center_unequal (sym : ∀ ⦃i j⦄, g i j → g j i)
    (hw : ∀ i, 0 ≤ w i) (total : mass w univ = 1) (a : Wing g x A)
    (small : mass w A ≤ 6/25) (n : ¬∃ B, Wing g x B ∧ Disjoint A B ∧
        (10/11)*mass w A ≤ mass w B) :
    Defense g w (trapRatio * (mass w A * (1-mass w A))) := by
  have hp := positive_mass hw A
  have wpos : 0 ≤ 2*mass w A := by linarith only [hp]
  have r : Raw (fun S ↦ central (mass w A) (mass w S) (mass w (S ∩ A)) (mark x S)) :=
    (((Raw.weight hw).scale wpos).add ((Raw.restrict hw A).scale wpos)).add
      ((Raw.dot x).scale (left_atom hp small))
  refine r.yields ?_ ?_
  · rw [hit (mem_univ x), total, univ_inter]
    unfold central
    ring
  intro S j
  apply central_near hp small (positive_mass hw S) (positive_mass hw _) (mark_bounds x S).1
  by_cases hx : x ∈ S
  · exact Or.inl (hit hx)
  right
  by_cases sub : S ⊆ A
  · exact Or.inl ⟨mono_mass hw sub, congrArg (mass w) (inter_eq_left.mpr sub)⟩
  right
  by_contra! large
  obtain ⟨B,_,sb,nx,jb,ab⟩ := extend_piece sym j (subset_univ _) hx
  have dis : Disjoint A B := by
    by_contra meet
    obtain ⟨v,va,vb⟩ := not_disjoint_iff.mp meet
    exact sub (sb.trans (stay jb (subset_univ _) a.shut nx va vb))
  exact n ⟨B,⟨jb,nx,ab⟩,dis,large.le.trans (mono_mass hw sb)⟩

omit [DecidableEq V] in
theorem Defense.mono {u v : ℝ} (h : Defense g w u) (le : u ≤ v) :
    Defense g w v := by
  obtain ⟨α,ha,one,b⟩ := h
  exact ⟨α,ha,one,fun S j ↦ (b S j).trans le⟩

theorem zero_lottery (hw : ∀ i, 0 ≤ w i) (hg : Joined g univ) : Lottery g w 0 :=
  two univ ∅ hg (joined_empty _) (disjoint_empty_right _) (a := 1) (b := 0)
    zero_le_one le_rfl le_rfl (by norm_num) (by rw [one_mul]; exact positive_mass hw _)
    (by rw [zero_mul])

theorem center_answer (sym : ∀ ⦃i j⦄, g i j → g j i)
    (hw : ∀ i, 0 ≤ w i) (total : mass w univ = 1) (hg : Joined g univ)
    (center : ∀ S, Joined g S → x ∉ S → mass w S ≤ 1/2) :
    Certificate g w := by
  obtain ⟨A,a,top⟩ := wing_max sym hw x
  have ha := center A a.j a.out
  have du := center_uniform hw total ha top
  have left := positive_mass hw A
  by_cases zero : mass w A = 0
  · exact ⟨0, le_rfl, zero_lottery hw hg, du.mono (by norm_num [lim,zero])⟩
  have pos := lt_of_le_of_ne left (Ne.symm zero)
  have rem : mass w (univ \ A) = 1 - mass w A := by linarith only [total,away w A]
  have d : Disjoint A (univ \ A) :=
    disjoint_left.mpr fun _ h h' ↦ (mem_sdiff.mp h').2 h
  have comp := a.complement sym hg
  have pp : 0 ≤ 1 - mass w A := by linarith only [ha]
  have nn := mul_nonneg left pp
  have lotto : Lottery g w (mass w A * (1-mass w A)) :=
    two A (univ \ A) a.j comp d (a := 1 - mass w A) (b := mass w A) pp left nn
      (by ring) (le_of_eq (mul_comm _ _)) (by rw [rem])
  by_cases adj : 6/25 ≤ mass w A
  · exact ⟨_,nn,lotto,du.mono (neat_large adj ha)⟩
  have hu := le_of_not_ge adj
  by_cases other : ∃ B, Wing g x B ∧ Disjoint A B ∧ (10/11)*mass w A ≤ mass w B
  · obtain ⟨B,b,dis,lb⟩ := other
    have j := anchor_remainder sym hg (a.union_closed b)
    have bp : 0 < mass w B := by linarith only [lb,pos]
    have c := away w (A ∪ B)
    rw [grow_mass w dis, total] at c
    have cl : 1 - 2*mass w A ≤ mass w (univ \ (A ∪ B)) := by
      linarith only [c,top B b.j b.out]
    have cp : 0 < mass w (univ \ (A ∪ B)) := by linarith only [cl,hu]
    have ad : Disjoint A (univ \ (A ∪ B)) :=
      disjoint_left.mpr fun _ hx hy ↦ (mem_sdiff.mp hy).2 (mem_union_left B hx)
    have bd : Disjoint B (univ \ (A ∪ B)) :=
      disjoint_left.mpr fun _ hx hy ↦ (mem_sdiff.mp hy).2 (mem_union_right A hx)
    exact ⟨_, by positivity, triple_lottery a.j b.j j dis ad bd pos bp cp,
      du.mono (neat_three pos hu lb cl)⟩
  · exact ⟨_,nn,lotto,center_unequal sym hw total a hu other⟩

end RootGame
end
