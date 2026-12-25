import KeyLoop

namespace VanReesKey

/-- At the identity key the product is p times the left quotient of p by q. -/
def first (p q : Point) : Point :=
  let (x,y,z,t) := p
  let (u,v,w,h) := q
  let d := x*v-y*u
  let r := z-w+u*d
  (-x-u,-y-v,-z-w+(u-x)*d,
    -t-h+(x*w+(x+u)*z)*d+r*((u-x)*d+y*(1-x^2)-z-v*(1-u^2)+w))

set_option maxHeartbeats 1600000 in
theorem first_formula (p q : Point) :
    mul p (mul q (mul q p)) = first p q := by
  obtain ⟨x,y,z,t⟩ := p
  obtain ⟨u,v,w,h⟩ := q
  have hx := cube x
  have hu := cube u
  simp only [first, mul, Prod.mk.injEq]
  grind

set_option maxHeartbeats 2400000 in
theorem first_braid (p q r : Point) :
    first p (first q (first p r)) = first q (first p (first q r)) := by
  obtain ⟨x,y,z,t⟩ := p
  obtain ⟨a,b,c,d⟩ := q
  obtain ⟨i,j,k,l⟩ := r
  have hx := cube x
  have ha := cube a
  have hi := cube i
  simp only [first, Prod.mk.injEq]
  grind

end VanReesKey

#print axioms VanReesKey.first
#print axioms VanReesKey.first_formula
#print axioms VanReesKey.first_braid
