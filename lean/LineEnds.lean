import LineShift

namespace KuhnLine.Box
open Equiv
variable {p d n : ℕ} (b : Box p (d+1))

theorem ahead_pos (r : b.room) (i : Fin (d+1)) (j : Fin (d+1)) :
    b.ahead.pos i.castSucc j = b.pos i.succ j := by
  obtain ⟨k,rfl⟩ := b.steps.surjective j
  have eq (l : Fin (d+1)) : b.ahead.steps.symm (b.steps (finRotate _ l)) = l :=
    b.ahead.steps.symm_apply_apply l
  apply Fin.ext
  simp only [pos,Equiv.symm_apply_apply]
  refine Fin.cases ?_ (fun x => ?_) k
  · have e := eq (Fin.last d)
    rw [finRotate_last] at e
    rw [e,ite_eq_right (by simp; omega),ite_eq_left (by simp)]
    change (if b.steps 0 = b.first then inc _ else _).val + 0 = _
    have ht : b.steps 0 = b.first := rfl
    simp [ht,inc, show (b.base b.first).val+1 < p from r]
  · have e := eq x.castSucc
    rw [rotate_cast] at e
    rw [e]
    have hne : b.steps x.succ ≠ b.first := fun h => Fin.succ_ne_zero x (b.steps.injective h)
    have a : b.ahead.base (b.steps x.succ) = b.base (b.steps x.succ) := ite_eq_right hne
    rw [a]
    simp

theorem ahead_face (r : b.room) (i : Fin (d+1)) :
    b.ahead.vertex n i.castSucc = b.vertex n i.succ := by
  funext j
  simp only [vertex]
  split
  · exact b.ahead_pos r i _
  · rfl

theorem ahead_colors (r : b.room) (f : Paint n p) (i : Fin (d+1)) :
    b.ahead.labels f i.castSucc = b.labels f i.succ :=
  Fin.ext (congrArg f.color (b.ahead_face r i))

theorem ahead_port (f : Paint n p) (r : b.room) {P : Order (d+2)}
    (u : Port (b.labels f) 0 P) :
    Port (b.ahead.labels f) (Fin.last (d+1)) (P * finRotate (d+2)) ∧
    direction b.ahead.steps (P * finRotate (d+2)) = -direction b.steps P :=
  at_ends (Nat.succ_pos _) u (b.ahead_colors r f) b.steps

theorem back_port (f : Paint n p) (r : b.space) {Q : Order (d+2)}
    (u : Port (b.labels f) (Fin.last (d+1)) Q) :
    ∃ P, Port (b.back.labels f) 0 P ∧ direction b.back.steps P = -direction b.steps Q := by
  let P := Q * (finRotate (d+2))⁻¹
  have he : P * finRotate (d+2) = Q := inv_mul_cancel_right _ _
  have hP : Port (b.back.labels f) 0 P := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have e := congrArg (fun σ : Order (d+2) => σ (Fin.last (d+1))) he
      rw [Perm.mul_apply,finRotate_last,u.at_hole] at e
      simpa using e
    · have e := congrArg (fun σ : Order (d+2) => σ j.castSucc) he
      rw [Perm.mul_apply,rotate_cast,u j.castSucc,ite_eq_right (Fin.castSucc_ne_last _)] at e
      have a := b.back.ahead_colors (b.back_room r) f j
      rw [b.back_ahead r] at a
      rw [e,ite_eq_right (Fin.succ_ne_zero _),a]
  have h := (b.back.ahead_port f (b.back_room r) hP).2
  rw [b.back_ahead r,he] at h
  exact ⟨P,hP,by rw [h,neg_neg]⟩

end KuhnLine.Box

#print axioms KuhnLine.Box.ahead_pos
#print axioms KuhnLine.Box.ahead_face
#print axioms KuhnLine.Box.ahead_colors
#print axioms KuhnLine.Box.ahead_port
#print axioms KuhnLine.Box.back_port
