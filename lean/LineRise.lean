import LineBorder

namespace KuhnLine.Box
open Equiv
variable {p d : ℕ}

def pop (π : Order (d+1)) : Order d := (Perm.decomposeFin (finRotate _ * π)).2

theorem pop_prepend (π : Order d) : pop (prepend π) = π := by
  rw [pop,prepend,mul_inv_cancel_left,Equiv.apply_symm_apply]

theorem prepend_pop (π : Order (d+1)) (h : π 0 = Fin.last d) :
    prepend (pop π) = π := by
  let σ := finRotate (d+1) * π
  have e : (Perm.decomposeFin σ).1 = 0 := by
    have a : Perm.decomposeFin.symm (Perm.decomposeFin σ) 0 = (Perm.decomposeFin σ).1 :=
      Perm.decomposeFin_symm_apply_zero _ _
    rwa [Equiv.symm_apply_apply,show σ 0 = 0 by
      unfold σ; rw [Perm.mul_apply,h,finRotate_last],eq_comm] at a
  have hp : ((0 : Fin (d+1)),pop π) = Perm.decomposeFin σ :=
    Prod.ext e.symm rfl
  rw [prepend,hp,Equiv.symm_apply_apply]
  exact inv_mul_cancel_left _ _

def top (hp : 0 < p) : Fin p := ⟨p-1, by omega⟩

def rise (b : Box p d) (hp : 0 < p) : Box p (d+1) :=
  ⟨Fin.lastCases (top hp) b.base,prepend b.steps⟩

def drop (c : Box p (d+1)) : Box p d :=
  ⟨fun i => c.base i.castSucc,pop c.steps⟩

theorem rise_last (b : Box p d) (hp : 0 < p) :
    (b.rise hp).first = Fin.last d := prepend_zero _

theorem rise_top (b : Box p d) (hp : 0 < p) :
    (b.rise hp).base (Fin.last d) = top hp := by simp [rise]

theorem rise_cast (b : Box p d) (hp : 0 < p) (j : Fin d) :
    (b.rise hp).base j.castSucc = b.base j := by simp [rise]

theorem rise_blocked (b : Box p d) (hp : 0 < p) : ¬ (b.rise hp).room := by
  rw [room,rise_last,rise_top,top]
  simp only
  omega

theorem rise_drop (b : Box p d) (hp : 0 < p) : (b.rise hp).drop = b := by
  have a : (b.rise hp).drop.base = b.base := funext (b.rise_cast hp)
  change Box.mk ((b.rise hp).drop.base) (pop (prepend b.steps)) = _
  rw [a,pop_prepend]

theorem drop_rise (c : Box p (d+1)) (hp : 0 < p) (h : c.first = Fin.last d)
    (r : ¬ c.room) : c.drop.rise hp = c := by
  have a : (c.drop.rise hp).base = c.base := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [rise_top]
      apply Fin.ext
      rw [room,h] at r
      have := (c.base (Fin.last d)).isLt
      change p - 1 = _
      omega
    · rw [rise_cast]
      rfl
  change Box.mk ((c.drop.rise hp).base) (prepend (pop c.steps)) = _
  rw [a,prepend_pop c.steps h]

end KuhnLine.Box

#print axioms KuhnLine.Box.pop
#print axioms KuhnLine.Box.pop_prepend
#print axioms KuhnLine.Box.prepend_pop
#print axioms KuhnLine.Box.top
#print axioms KuhnLine.Box.rise
#print axioms KuhnLine.Box.drop
#print axioms KuhnLine.Box.rise_last
#print axioms KuhnLine.Box.rise_top
#print axioms KuhnLine.Box.rise_cast
#print axioms KuhnLine.Box.rise_blocked
#print axioms KuhnLine.Box.rise_drop
#print axioms KuhnLine.Box.drop_rise
