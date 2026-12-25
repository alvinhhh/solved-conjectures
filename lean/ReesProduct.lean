import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod

/-! A commutative central extension for Kinyon and Wanless, Problem 3. -/
namespace ReesPlane

abbrev K := ZMod 3
abbrev Point := K × K × K × K × K

def mul (p q : Point) : Point :=
  let (x,y,z,w,r) := p
  let (u,v,m,t,s) := q
  (x+u,y+v,z+m,w+t+(x-u)*(y*m-z*v),
    r+s+(y-v)*(w*m-z*t)+x*m*(z*(y^2-y*v-v^2)+m*y^2)
      +u*z*(m*(v^2-v*y-y^2)+z*v^2))

theorem size : Fintype.card Point = 243 := by
  simp [Point, K, ZMod.card]

theorem unit (p : Point) : mul 0 p = p ∧ mul p 0 = p := by
  obtain ⟨x,y,z,w,r⟩ := p
  change mul (0,0,0,0,0) _ = _ ∧ mul _ (0,0,0,0,0) = _
  simp [mul]

theorem comm (p q : Point) : mul p q = mul q p := by
  obtain ⟨x,y,z,w,r⟩ := p
  obtain ⟨u,v,m,t,s⟩ := q
  simp only [mul, Prod.mk.injEq]
  grind

theorem neg_mul (p q : Point) : mul (-p) (-q) = -mul p q := by
  obtain ⟨x,y,z,w,r⟩ := p
  obtain ⟨u,v,m,t,s⟩ := q
  simp only [mul, Prod.neg_mk, Prod.mk.injEq]
  grind

theorem square (p : Point) : mul p p = -p := by
  obtain ⟨x,y,z,w,r⟩ := p
  simp only [mul, Prod.neg_mk, Prod.mk.injEq]
  grind

set_option maxHeartbeats 1400000 in
theorem cancel (p q : Point) : mul (-p) (mul p q) = q := by
  obtain ⟨x,y,z,w,r⟩ := p
  obtain ⟨u,v,m,t,s⟩ := q
  simp only [mul, Prod.mk.injEq]
  grind

set_option maxHeartbeats 1400000 in
theorem balance (p q : Point) : mul (mul p q) (mul p (-q)) = -p := by
  obtain ⟨x,y,z,w,r⟩ := p
  obtain ⟨u,v,m,t,s⟩ := q
  simp only [mul, Prod.neg_mk, Prod.mk.injEq]
  grind

set_option maxHeartbeats 2800000 in
theorem braid (p q z : Point) :
    mul p (mul (-q) (mul p z)) = mul q (mul (-p) (mul q z)) := by
  obtain ⟨a,b,c,d,e⟩ := p
  obtain ⟨i,j,k,l,h⟩ := q
  obtain ⟨x,y,z,w,r⟩ := z
  simp only [mul, Prod.mk.injEq]
  grind

end ReesPlane

#print axioms ReesPlane.K
#print axioms ReesPlane.Point
#print axioms ReesPlane.mul
#print axioms ReesPlane.size
#print axioms ReesPlane.unit
#print axioms ReesPlane.comm
#print axioms ReesPlane.neg_mul
#print axioms ReesPlane.square
#print axioms ReesPlane.cancel
#print axioms ReesPlane.balance
#print axioms ReesPlane.braid
