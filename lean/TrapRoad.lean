import TrapFrame
import TrapCore

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000

noncomputable section
namespace RootGame
open Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {g : V → V → Prop} {w : V → ℝ}
    {S T L B : Finset V} {s t a : V}

/-- Two supported arms and the intervening cut define the three connections. -/
theorem Step.routes (h : Step g L T B a) (sym : ∀ ⦃i j⦄, g i j → g j i)
    (as' : Arm g S s) (at' : Arm g T t) (sl : S ⊆ L)
    (jl : Joined g L) (jk : Joined g (univ \ ((univ \ L) \ B))) :
    ∃ P Q W, Road g ((univ \ L) \ B) S T a s t P Q W := by
  let K := ((univ : Finset V) \ L) \ B
  let P := insert a L \ S.erase s
  let Q := insert a B \ T.erase t
  let W := ((univ : Finset V) \ K) \ (S.erase s ∪ T.erase t)
  have lb : Disjoint L B :=
    disjoint_left.mpr fun _ hi hj ↦ (mem_sdiff.mp (h.sub hj)).2 hi
  have ks : Disjoint K S :=
    disjoint_left.mpr fun _ hi hj ↦ (mem_sdiff.mp (mem_sdiff.mp hi).1).2 (sl hj)
  have kt : Disjoint K T :=
    disjoint_left.mpr fun _ hi hj ↦ (mem_sdiff.mp hi).2 (h.stay hj)
  have st := lb.mono sl h.stay
  have ak : a ∈ K := h.piece.root
  have ans := disjoint_left.mp ks ak
  have ant := disjoint_left.mp kt ak
  have sn := disjoint_left.mp st as'.root
  have tn := disjoint_left.mp st.symm at'.root
  obtain ⟨l,lh,el⟩ := h.left
  obtain ⟨b,bh,eb⟩ := h.right
  have jp : Joined g P := anchor_remainder sym (add_point jl lh el (sym el)) (trim as' _)
  have jq : Joined g Q := anchor_remainder sym (add_point h.joined bh eb (sym eb)) (trim at' _)
  have jw : Joined g W := by
    have eq : W = ((univ \ K) \ S.erase s) \ T.erase t := by
      ext
      simp only [W, mem_sdiff, mem_union, not_or, and_assoc]
    rw [eq]
    exact anchor_remainder sym (anchor_remainder sym jk (trim as' _)) (trim at' _)
  refine ⟨P,Q,W,ks,kt,st,jp,jq,jw,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [P,ans]
  · simp [Q,ant]
  · exact mem_sdiff.mpr ⟨mem_insert_of_mem (sl as'.root),notMem_erase _ _⟩
  · simp [W,disjoint_left.mp ks.symm as'.root,sn]
  · exact mem_sdiff.mpr ⟨mem_insert_of_mem (h.stay at'.root),notMem_erase _ _⟩
  · simp [W,disjoint_left.mp kt.symm at'.root,tn]
  · intro i hi sub
    rcases sub with ip | iq
    · exact (mem_insert.mp (mem_sdiff.mp ip).1).resolve_right
        (mem_sdiff.mp (mem_sdiff.mp hi).1).2
    · exact (mem_insert.mp (mem_sdiff.mp iq).1).resolve_right (mem_sdiff.mp hi).2
  · intro i hi sub
    by_contra ne
    have ins := mem_erase.mpr ⟨ne,hi⟩
    exact sub.elim (fun ip ↦ (mem_sdiff.mp ip).2 ins)
      (fun iw ↦ (mem_sdiff.mp iw).2 (mem_union_left _ ins))
  · intro i hi sub
    by_contra ne
    have ins := mem_erase.mpr ⟨ne,hi⟩
    exact sub.elim (fun iq ↦ (mem_sdiff.mp iq).2 ins)
      (fun iw ↦ (mem_sdiff.mp iw).2 (mem_union_right _ ins))
  · exact disjoint_left.mpr fun _ hi iw ↦ (mem_sdiff.mp (mem_sdiff.mp iw).1).2 hi
  · exact disjoint_left.mpr fun _ hi iq ↦ (mem_insert.mp (mem_sdiff.mp iq).1).elim
      (fun eq ↦ ans (eq ▸ hi)) (disjoint_left.mp lb (sl hi))
  · exact disjoint_left.mpr fun _ hi ip ↦ (mem_insert.mp (mem_sdiff.mp ip).1).elim
      (fun eq ↦ ant (eq ▸ hi)) (disjoint_left.mp lb.symm (h.stay hi))
  · intro i ip iq iw
    have ne : i ≠ a := fun eq ↦ (mem_sdiff.mp (mem_sdiff.mp iw).1).2 (eq.symm ▸ ak)
    exact disjoint_left.mp lb ((mem_insert.mp (mem_sdiff.mp ip).1).resolve_left ne)
      ((mem_insert.mp (mem_sdiff.mp iq).1).resolve_left ne)

theorem split_lottery (total : mass w univ = 3)
    (j : Joined g L) (k : Joined g (univ \ L)) {z : ℝ}
    (hz : 0 ≤ z) (hu : z ≤ 1/2) (eq : mass w L = 1+z) : Lottery g w (prize z) := by
  have right : mass w (univ \ L) = 2-z := by linarith only [away w L,total,eq]
  have dis : Disjoint L (univ \ L) :=
    disjoint_left.mpr fun _ h h' ↦ (mem_sdiff.mp h').2 h
  have l : 0 ≤ 1+z := by linarith
  have r : 0 ≤ 2-z := by linarith
  refine two L (univ \ L) j k dis (a := (2-z)/3) (b := (1+z)/3)
      (by linarith) (by linarith) (div_nonneg (mul_nonneg l r) (by norm_num)) (by ring) ?_ ?_
  · rw [eq]
    exact le_of_eq (by unfold prize; ring)
  · rw [right]
    exact le_of_eq (by unfold prize; ring)

theorem cross_three (sym : ∀ ⦃i j⦄, g i j → g j i) (hw : ∀ i, 0 ≤ w i)
    (total : mass w univ = 3) (m : March g w S T L)
    (h : Step g L T B a) (jb : Joined g (univ \ B)) (cap : mass w B < 3/2)
    (bs : Arm g S s) (bt : Arm g T t) (bk : Branch g w ((univ \ L) \ B) a)
    (order : mass w ((univ \ L) \ B) ≤ mass w T) (order' : mass w T ≤ mass w S) :
    Certificate g w := by
  let d := max (mass w L) (mass w B)
  let K := ((univ : Finset V) \ L) \ B
  have l : mass w L ≤ d := le_max_left _ _
  have r : mass w B ≤ d := le_max_right _ _
  have half : d ≤ 3/2 := max_le m.cap cap.le
  have sum : mass w K + mass w B + mass w L = 3 := by
    unfold K
    rw [split_mass w h.sub, away, total]
  have ml : 3 - 2*d ≤ mass w K := by linarith only [sum,l,r]
  have sr := (mono_mass hw m.left).trans l
  have one : 1 ≤ d := by linarith only [ml,order,order',sr]
  have low : 0 ≤ d-1 := sub_nonneg.mpr one
  have up : d-1 ≤ 1/2 := by linarith only [half]
  have p : Lottery g w (prize (d-1)) := by
    rcases le_total (mass w L) (mass w B) with e | e
    · apply split_lottery total h.joined jb low up
      unfold d
      rw [max_eq_right e]
      ring
    · apply split_lottery total m.jl m.jr low up
      unfold d
      rw [max_eq_left e]
      ring
  have ka : Part g w (d-1) K a :=
    ⟨bk.toArm,by linarith only [ml],by linarith only [order,order',sr]⟩
  have sb : Part g w (d-1) S s :=
    ⟨bs,by linarith only [ml,order,order'],by linarith only [sr]⟩
  have tc : Part g w (d-1) T t :=
    ⟨bt,by linarith only [ml,order],by linarith only [order',sr]⟩
  obtain ⟨P,Q,W,paths⟩ := h.routes sym bs bt m.left m.jl bk.rear
  exact paths.complete sym hw total ka sb tc low up p

theorem without_center [Nonempty V] (sym : ∀ ⦃i j⦄, g i j → g j i)
    (hw : ∀ i, 0 ≤ w i) (total : mass w univ = 3) (all : Joined g univ)
    (absent : ¬∃ x, Center g w x) : Certificate g w := by
  classical
  have avail (x : V) := branch sym hw total all (x := x) (fun q ↦ absent ⟨x,q⟩)
  let F : V → Finset V := fun x ↦ Classical.choose (avail x)
  have bhf : ∀ i, Branch g w (F i) i := fun i ↦ Classical.choose_spec (avail i)
  have f : ∀ i, Arm g (F i) i := fun i ↦ (bhf i).toArm
  obtain ⟨s,_,first⟩ := select_arm hw F f (univ_nonempty : (univ : Finset V).Nonempty)
  have non : (univ \ F s).Nonempty := by
    apply nonempty_of_ne_empty
    intro h
    have z := away w (F s)
    rw [h, show mass w ∅ = 0 by simp [mass]] at z
    linarith only [z,total,(bhf s).small]
  obtain ⟨t,ht,second⟩ := select_arm hw F f non
  obtain ⟨ts,dis⟩ := first t (mem_univ t)
  have st := dis (mem_sdiff.mp ht).2
  obtain ⟨L,m,top⟩ := maximal_march (bhf s) st
  have large : ¬ univ \ L ⊆ F t := by
    intro q
    linarith only [total,away w L,mono_mass hw q,(bhf t).small,m.cap]
  have sl := m.left (f s).root
  have start := reach_start ⟨s,sl⟩ m.right (f t).connected (bhf t).rear large
  obtain ⟨B,a,h⟩ := step sym m.jr start ⟨t,(f t).root⟩
  obtain ⟨jb,cap⟩ := h.excess sym total m top
  obtain ⟨ar,nb⟩ := mem_sdiff.mp h.piece.root
  have nl := (mem_sdiff.mp ar).2
  have ns : a ∉ F s := fun q ↦ nl (m.left q)
  have nt : a ∉ F t := fun q ↦ nb (h.stay q)
  have da := (first a (mem_univ a)).2 ns
  obtain ⟨ord,dd⟩ := second a (mem_sdiff.mpr ⟨mem_univ _,ns⟩)
  have dl := (f a).separate m.jl nl sl (disjoint_left.mp da (f s).root)
  have db := (f a).separate h.joined nb (h.stay (f t).root) (disjoint_left.mp (dd nt) (f t).root)
  have he := h.eq_branch (bhf a) ⟨s,sl⟩ dl db
  refine cross_three sym hw total m h jb cap (f s) (f t) ?_ ?_ ts
  · rw [he]
    exact bhf a
  · rw [he]
    exact ord

end RootGame
end
