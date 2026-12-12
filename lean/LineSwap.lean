import LineBox

namespace KuhnLine.Box
open Equiv
variable {n p d : ℕ} (b : Box p d)

def exchange (x y : Fin d) : Box p d := ⟨b.base,b.steps * swap x y⟩

theorem exchange_twice (x y : Fin d) :
    (b.exchange x y).exchange x y = b := by
  simp [exchange,mul_assoc]

theorem exchange_pos {x y : Fin d} {h i : Fin (d+1)}
    (hx : x.val + 1 = h.val) (hy : y.val = h.val) (ne : i ≠ h) (j : Fin d) :
    (b.exchange x y).pos i j = b.pos i j := by
  have diff : i.val ≠ h.val := fun e => ne (Fin.ext e)
  have lt : ((swap x y) (b.steps.symm j)).val < i.val ↔ (b.steps.symm j).val < i.val := by
    by_cases ax : b.steps.symm j = x
    · rw [ax,swap_apply_left]
      omega
    by_cases ay : b.steps.symm j = y
    · rw [ay,swap_apply_right]
      omega
    rw [swap_apply_of_ne_of_ne ax ay]
  apply Fin.ext
  simp only [pos,exchange]
  exact congrArg ((b.base j).val + ·) (if_congr lt rfl rfl)

theorem exchange_face {x y : Fin d} {h i : Fin (d+1)}
    (hx : x.val + 1 = h.val) (hy : y.val = h.val) (ne : i ≠ h) :
    (b.exchange x y).vertex n i = b.vertex n i := by
  funext j
  simp only [vertex]
  split
  · exact b.exchange_pos hx hy ne _
  · rfl

theorem exchange_port (f : Paint n p) {x y : Fin d} {h : Fin (d+1)}
    (hx : x.val + 1 = h.val) (hy : y.val = h.val)
    {P : Order (d+1)} (u : Port (b.labels f) h P) :
    Port ((b.exchange x y).labels f) h P ∧
      direction (b.exchange x y).steps P = -direction b.steps P := by
  refine interior u (fun i ne => ?_) b.steps (show x ≠ y by intro e; subst y; omega)
  apply Fin.ext
  exact congrArg f.color (b.exchange_face hx hy ne)

theorem same_color {b c : Box p d} (f : Paint n p) {i j : Fin (d+1)}
    (e : b.vertex n i = c.vertex n j) : b.labels f i = c.labels f j :=
  Fin.ext (congrArg f.color e)

end KuhnLine.Box

#print axioms KuhnLine.Box.exchange
#print axioms KuhnLine.Box.exchange_twice
#print axioms KuhnLine.Box.exchange_pos
#print axioms KuhnLine.Box.exchange_face
#print axioms KuhnLine.Box.exchange_port
#print axioms KuhnLine.Box.same_color
