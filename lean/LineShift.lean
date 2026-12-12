import LineBox

namespace KuhnLine.Box
open Equiv
variable {p d : ℕ}

def inc (a : Fin p) : Fin p := if h : a.val + 1 < p then ⟨a.val+1,h⟩ else a
def dec (a : Fin p) : Fin p := ⟨a.val-1,by omega⟩

theorem dec_inc (a : Fin p) (h : a.val+1 < p) : dec (inc a) = a := by
  apply Fin.ext
  simp [inc,h,dec]

theorem inc_dec (a : Fin p) (h : 0 < a.val) : inc (dec a) = a := by
  have he : a.val-1+1 = a.val := by omega
  apply Fin.ext
  simp [inc,dec,he,a.isLt]

variable (b : Box p (d+1))

def first := b.steps 0
def final := b.steps (Fin.last d)
def room := (b.base b.first).val + 1 < p
def space := 0 < (b.base b.final).val

def ahead : Box p (d+1) :=
  ⟨fun j => if j = b.first then inc (b.base j) else b.base j,
    b.steps * finRotate (d+1)⟩

def back : Box p (d+1) :=
  ⟨fun j => if j = b.final then dec (b.base j) else b.base j,
    b.steps * (finRotate (d+1))⁻¹⟩

theorem ahead_final : b.ahead.final = b.first := by
  simp [ahead,final,first,Perm.mul_apply]

theorem back_first : b.back.first = b.final := by
  have e : (finRotate (d+1))⁻¹ 0 = Fin.last d :=
    (finRotate (d+1)).symm_apply_eq.mpr finRotate_last.symm
  simp [back,first,final,Perm.mul_apply,e]

theorem ahead_space (h : b.room) : b.ahead.space := by
  rw [space,b.ahead_final]
  simp [ahead,inc,show (b.base b.first).val+1 < p from h]

theorem back_room (h : b.space) : b.back.room := by
  rw [room,b.back_first]
  simp [back,dec]
  unfold space at h
  omega

theorem ahead_back (h : b.room) : b.ahead.back = b := by
  have e : (b.ahead.back).base = b.base := by
    funext j
    simp only [back,b.ahead_final]
    simp only [ahead]
    by_cases hj : j = b.first
    · subst j
      simpa using dec_inc (b.base b.first) h
    simp [hj]
  change Box.mk (b.ahead.back.base) (b.steps * finRotate _ * (finRotate _)⁻¹) = _
  rw [e,mul_inv_cancel_right]

theorem back_ahead (h : b.space) : b.back.ahead = b := by
  have e : (b.back.ahead).base = b.base := by
    funext j
    simp only [ahead,b.back_first]
    simp only [back]
    by_cases hj : j = b.final
    · subst j
      simpa using inc_dec (b.base b.final) h
    simp [hj]
  change Box.mk (b.back.ahead.base) (b.steps * (finRotate _)⁻¹ * finRotate _) = _
  rw [e,inv_mul_cancel_right]

end KuhnLine.Box

#print axioms KuhnLine.Box.inc
#print axioms KuhnLine.Box.dec
#print axioms KuhnLine.Box.dec_inc
#print axioms KuhnLine.Box.inc_dec
#print axioms KuhnLine.Box.first
#print axioms KuhnLine.Box.final
#print axioms KuhnLine.Box.room
#print axioms KuhnLine.Box.space
#print axioms KuhnLine.Box.ahead
#print axioms KuhnLine.Box.back
#print axioms KuhnLine.Box.ahead_final
#print axioms KuhnLine.Box.back_first
#print axioms KuhnLine.Box.ahead_space
#print axioms KuhnLine.Box.back_room
#print axioms KuhnLine.Box.ahead_back
#print axioms KuhnLine.Box.back_ahead
