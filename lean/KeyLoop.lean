import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod

/-! An order-81 example for Kinyon and Wanless, Problem 5. -/

namespace VanReesKey

abbrev F := ZMod 3
abbrev Point := F × F × F × F

def mul (p q : Point) : Point :=
  let (x,y,z,t) := p
  let (u,v,w,h) := q
  let d := x*v-y*u
  (x+u,y+v,z+w+x*d,t+h+z*(u+x)*d+w*(x*d+y*(1-x^2)-z))

theorem size : Fintype.card Point = 81 := by
  simp [Point, F, ZMod.card]

theorem unit (p : Point) : mul 0 p = p ∧ mul p 0 = p := by
  obtain ⟨x,y,z,t⟩ := p
  change mul (0,0,0,0) (x,y,z,t) = _ ∧ mul (x,y,z,t) (0,0,0,0) = _
  simp [mul]

theorem cube : ∀ x : F, x^3 = x := by decide +kernel

set_option maxHeartbeats 700000 in
theorem left_three (p q : Point) : mul p (mul p (mul p q)) = q := by
  obtain ⟨x,y,z,t⟩ := p
  obtain ⟨a,b,c,d⟩ := q
  have hx := cube x
  have ha := cube a
  simp only [mul, Prod.mk.injEq]
  grind

set_option maxHeartbeats 700000 in
theorem right_three (p q : Point) : mul (mul (mul q p) p) p = q := by
  obtain ⟨x,y,z,t⟩ := p
  obtain ⟨a,b,c,d⟩ := q
  have hx := cube x
  have ha := cube a
  simp only [mul, Prod.mk.injEq]
  grind

set_option maxHeartbeats 1600000 in
theorem left_braid (p q r : Point) :
    mul p (mul q (mul q (mul p r))) = mul q (mul p (mul p (mul q r))) := by
  obtain ⟨x,y,z,t⟩ := p
  obtain ⟨a,b,c,d⟩ := q
  obtain ⟨i,j,k,l⟩ := r
  have hx := cube x
  have ha := cube a
  have hi := cube i
  simp only [mul, Prod.mk.injEq]
  grind

set_option maxHeartbeats 1600000 in
theorem right_braid (p q r : Point) :
    mul (mul (mul (mul r p) q) q) p = mul (mul (mul (mul r q) p) p) q := by
  obtain ⟨x,y,z,t⟩ := p
  obtain ⟨a,b,c,d⟩ := q
  obtain ⟨i,j,k,l⟩ := r
  have hx := cube x
  have ha := cube a
  have hi := cube i
  simp only [mul, Prod.mk.injEq]
  grind

end VanReesKey

#print axioms VanReesKey.F
#print axioms VanReesKey.Point
#print axioms VanReesKey.mul
#print axioms VanReesKey.size
#print axioms VanReesKey.unit
#print axioms VanReesKey.cube
#print axioms VanReesKey.left_three
#print axioms VanReesKey.right_three
#print axioms VanReesKey.left_braid
#print axioms VanReesKey.right_braid
