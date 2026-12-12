import LineRise

namespace KuhnLine.Box
open Equiv
variable {n p d : ℕ} (b : Box p d) (hp : 0 < p)

theorem rise_old (i : Fin (d+1)) (j : Fin d) :
    (b.rise hp).pos i.succ j.castSucc = b.pos i j := by
  have e : (b.rise hp).steps.symm j.castSucc = (b.steps.symm j).succ := by
    apply (b.rise hp).steps.injective
    rw [Equiv.apply_symm_apply]
    change j.castSucc = prepend b.steps _
    rw [prepend_succ,Equiv.apply_symm_apply]
  apply Fin.ext
  simp only [pos,rise_cast,e,Fin.val_succ,Nat.succ_lt_succ_iff]

theorem rise_new (i : Fin (d+1)) :
    (b.rise hp).pos i.succ (Fin.last d) = Fin.last p := by
  have e : (b.rise hp).steps.symm (Fin.last d) = 0 :=
    (b.rise hp).steps.symm_apply_eq.mpr (b.rise_last hp).symm
  apply Fin.ext
  have a : (0 : Fin (d+1)).val < i.succ.val := Nat.succ_pos _
  simp only [pos,rise_top,e,ite_eq_left a,top,Fin.val_last]
  omega

theorem rise_face (i : Fin (d+1)) :
    (b.rise hp).vertex n i.succ = b.vertex n i := by
  funext j
  by_cases l : j.val < d
  · let t : Fin d := ⟨j.val,l⟩
    have ht : j.val < d+1 := by omega
    simp only [vertex,dite_eq_left l,dite_eq_left ht]
    exact b.rise_old hp i t
  rw [b.fixed i j (Nat.le_of_not_gt l)]
  by_cases m : j.val < d+1
  · have h : (⟨j.val,m⟩ : Fin (d+1)) = Fin.last d :=
      Fin.ext (show j.val = d by omega)
    simp only [vertex,dite_eq_left m,h,rise_new]
  exact (b.rise hp).fixed _ _ (Nat.le_of_not_gt m)

theorem rise_colors (f : Paint n p) (i : Fin (d+1)) :
    (b.rise hp).labels f i.succ = (b.labels f i).castSucc :=
  Fin.ext (congrArg f.color (b.rise_face hp i))

theorem rise_port (f : Paint n p) {P : Order (d+1)}
    (a : ∀ i, P i = b.labels f i) :
    Port ((b.rise hp).labels f) 0 (prepend P) ∧
    direction (b.rise hp).steps (prepend P) = direction b.steps P := by
  apply between
  intro i
  rw [a i,b.rise_colors hp f]

theorem drop_port (f : Paint n p) {Q : Order (d+2)}
    (h : Port ((b.rise hp).labels f) 0 Q) :
    ∃ P : Order (d+1), (∀ i, P i = b.labels f i) ∧
      direction b.steps P = direction (b.rise hp).steps Q := by
  have eq := prepend_pop Q h.at_hole
  have a (i : Fin (d+1)) : pop Q i = b.labels f i := by
    apply Fin.castSucc_injective
    rw [← prepend_succ (pop Q) i,eq,h i.succ,ite_eq_right (Fin.succ_ne_zero _),
      b.rise_colors hp f]
  exact ⟨pop Q,a,by rw [← (b.rise_port hp f a).2,eq]⟩

end KuhnLine.Box

#print axioms KuhnLine.Box.rise_old
#print axioms KuhnLine.Box.rise_new
#print axioms KuhnLine.Box.rise_face
#print axioms KuhnLine.Box.rise_colors
#print axioms KuhnLine.Box.rise_port
#print axioms KuhnLine.Box.drop_port
