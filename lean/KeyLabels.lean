import KeyLaws

/-! Triangular coordinates for the 81 column quasigroups. -/
namespace VanReesKey

def shift (k : Point) (x y : F) : F :=
  let (a,b,_,_) := k
  x^2*y+a*x*y-b*x^2

def shear (k : Point) (x y z : F) : F :=
  let (a,b,c,_) := k
  (-(a^2*y^2)) + a^2*y*z - a*b*x*z + (a*b-a*c)*x*y +
    (b^2+b*c+a^2*b^2)*x^2 + (a^2-1)*b*x^2*y

def liftLabel (k p : Point) : Point :=
  let (x,y,z,t) := p
  let s := z + shift k x y
  (x,y,s,t+(s^2-y*(1-x^2)*s+shear k x y z))

def readLabel (k p : Point) : Point :=
  let (x,y,s,t) := p
  let z := s - shift k x y
  (x,y,z,t-(s^2-y*(1-x^2)*s+shear k x y z))

def label (k : Point) : Point ≃ Point where
  toFun := liftLabel k
  invFun := readLabel k
  left_inv := by
    rintro ⟨x,y,z,t⟩
    simp [liftLabel, readLabel]
  right_inv := by
    rintro ⟨x,y,z,t⟩
    simp [liftLabel, readLabel]

def model (a : F) (p q : Point) : Point :=
  let (x,y,z,t) := p
  let (u,v,w,h) := q
  let d := x*v-y*u
  (-x-u,-y-v,-z-w,-t-h-d^2+(u*z-x*w)*d+a*(x*u*(x+u)-a*(x-u)^2)*(v-y)^2)

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 2500 in
theorem key_normal (k p q : Point) :
    key k (label k p) (label k q) = label k (model k.1 p q) := by
  obtain ⟨a,b,c,d⟩ := k
  obtain ⟨x,y,z,t⟩ := p
  obtain ⟨u,v,w,h⟩ := q
  have ha := cube a
  have hb := cube b
  have hx := cube x
  have hy := cube y
  have hu := cube u
  have hv := cube v
  simp only [label, Equiv.coe_fn_mk, liftLabel, shift, shear, model, key, rd, ld, mul, Prod.mk.injEq]
  grind

theorem model_iso (k : Point) : Isomorphic (model k.1) (key k) :=
  ⟨label k, key_normal k⟩

end VanReesKey

#print axioms VanReesKey.shift
#print axioms VanReesKey.shear
#print axioms VanReesKey.liftLabel
#print axioms VanReesKey.readLabel
#print axioms VanReesKey.label
#print axioms VanReesKey.model
#print axioms VanReesKey.key_normal
#print axioms VanReesKey.model_iso
