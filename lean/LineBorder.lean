import LineShift

/-! The lower face cannot carry a port of the last kind. A blocked
first step must belong to the largest coordinate. -/
namespace KuhnLine.Box
variable {p d n : ℕ} (b : Box p (d+1))

theorem first_high (r : ¬b.room) {i : Fin (d+2)} (hi : i ≠ 0) :
    (b.pos i b.first).val = p := by
  have eq : b.steps.symm b.first = 0 := b.steps.symm_apply_apply _
  have e : (0 : Fin (d+1)).val < i.val := by
    have : i.val ≠ 0 := fun h => hi (Fin.ext h)
    change 0 < i.val
    omega
  simp only [pos,eq,ite_eq_left e]
  unfold room at r
  have := (b.base b.first).isLt
  omega

theorem final_low (r : ¬b.space) {i : Fin (d+2)} (hi : i ≠ Fin.last (d+1)) :
    (b.pos i b.final).val = 0 := by
  have eq : b.steps.symm b.final = Fin.last d := b.steps.symm_apply_apply _
  have e : ¬ (Fin.last d).val < i.val := by
    have : i.val ≠ d+1 := fun e => hi (Fin.ext e)
    rw [Fin.val_last]
    omega
  simp only [pos,eq,ite_eq_right e]
  unfold space at r
  omega

theorem room_or_last (f : Paint n p) (hd : d+1 ≤ n)
    {P : Order (d+2)} (u : Port (b.labels f) 0 P) (r : ¬b.room) :
    b.first = Fin.last d := by
  obtain ⟨i,ne,eq⟩ := port_color u (Fin.last d)
  have a : f.color (b.vertex n i) = d := congrArg Fin.val eq
  have bnd := f.high (b.vertex n i) (b.first.castLE hd)
    (by rw [b.free i b.first hd]; exact b.first_high r ne)
  rw [a,Fin.val_castLE] at bnd
  apply Fin.ext
  rw [Fin.val_last]
  omega

theorem last_space (f : Paint n p) (hd : d+1 ≤ n)
    {P : Order (d+2)} (u : Port (b.labels f) (Fin.last (d+1)) P) : b.space := by
  obtain ⟨i,ne,eq⟩ := port_color u b.final
  by_contra bad
  apply f.low (b.vertex n i) (b.final.castLE hd)
  · rw [b.free i b.final hd]
    exact b.final_low bad ne
  · exact congrArg Fin.val eq

end KuhnLine.Box

#print axioms KuhnLine.Box.first_high
#print axioms KuhnLine.Box.final_low
#print axioms KuhnLine.Box.room_or_last
#print axioms KuhnLine.Box.last_space
