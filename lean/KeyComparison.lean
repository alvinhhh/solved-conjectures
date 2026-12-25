import KeyAnswer

/-! All columns in Liu's example (Hexagon 2612.04659v1, equations 1–3) give isomorphic systems. -/

namespace VanReesKey.Liu

def product (p q : Point) : Point :=
  let (x,y,z,t) := p
  let (u,v,w,h) := q
  let f := y*u+x*v-y*u^2*v-x*u*v^2-x*y^2*u-x^2*y*v
  let g := z*v^2-y*v*w+y*z*v-y^2*w+y*u*v^2+y*u^2*v+y^2*u*v-y^2*u^2
    - x*y*v^2+x*y*u*v-x*y^2*v+x*y^2*u
  (x+u,y+v,z+w+f,t+h+g)

theorem division (p q : Point) :
    product p (product p (product p q)) = q ∧
    product (product (product q p) p) p = q := by
  obtain ⟨x,y,z,t⟩ := p
  obtain ⟨u,v,w,h⟩ := q
  have hx := cube x
  have hy := cube y
  have hu := cube u
  have hv := cube v
  simp only [product, Prod.mk.injEq]
  grind

def star (k p q : Point) : Point :=
  let r := product (product p k) k
  let s := product (product q k) k
  product r (product s (product s p))

def height (a b x y : F) := b*(y+b)*(1-x^2)+a*(a-x)*(1-y^2)
def last (a b c x y : F) := b^2*x^2+a*b*x*y-((a+b)^2+c+b*x)*y^2

def transport (k : Point) : Point ≃ Point :=
  let (a,b,c,_) := k
  { toFun := fun (x,y,z,t) => (x,y-b,z+height a b x y,t+last a b c x y)
    invFun := fun (x,y,z,t) => (x,y+b,z-height a b x (y+b),t-last a b c x (y+b))
    left_inv := by rintro ⟨x,y,z,t⟩; simp
    right_inv := by rintro ⟨x,y,z,t⟩; simp }

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 3200 in
theorem to_key (k p q : Point) :
    star k (transport k p) (transport k q) = transport k (star 0 p q) := by
  obtain ⟨a,b,c,d⟩ := k
  obtain ⟨x,y,z,t⟩ := p
  obtain ⟨u,v,w,h⟩ := q
  have ha := cube a
  have hb := cube b
  have hx := cube x
  have hy := cube y
  have hu := cube u
  have hv := cube v
  simp only [star, transport, height, last, Equiv.coe_fn_mk, product, Prod.mk.injEq]
  grind

theorem all_columns (k l : Point) : Isomorphic (star k) (star l) := by
  refine ⟨(transport k).symm.trans (transport l), ?_⟩
  intro p q
  obtain ⟨x, rfl⟩ := (transport k).surjective p
  obtain ⟨y, rfl⟩ := (transport k).surjective q
  simp only [Equiv.trans_apply, to_key, Equiv.symm_apply_apply]

end VanReesKey.Liu

namespace VanReesKey

/-- The two examples have respectively two and one isomorphism classes of column systems. -/
theorem comparison (k l : Point) :
    (Isomorphic (key k) (key l) ↔ (k.1 = 0 ↔ l.1 = 0)) ∧
    (Isotopic (key k) (key l) ↔ (k.1 = 0 ↔ l.1 = 0)) ∧
    Isomorphic (Liu.star k) (Liu.star l) :=
  ⟨isomorphism_iff k l, isotopy_iff k l, Liu.all_columns k l⟩

end VanReesKey

#print axioms VanReesKey.Liu.product
#print axioms VanReesKey.Liu.division
#print axioms VanReesKey.Liu.star
#print axioms VanReesKey.Liu.height
#print axioms VanReesKey.Liu.last
#print axioms VanReesKey.Liu.transport
#print axioms VanReesKey.Liu.to_key
#print axioms VanReesKey.Liu.all_columns
#print axioms VanReesKey.comparison
