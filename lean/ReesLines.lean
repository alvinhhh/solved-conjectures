import ReesProduct

namespace ReesPlane

def scale (a : K) (p : Point) : Point :=
  let (x,y,z,w,r) := p
  (a*x,a*y,a*z,a*w,a*r)

/-- All products of a power of p and a power of q. -/
def chart (p q : Point) (a b : K) := mul (scale a p) (scale b q)

private theorem cube : ∀ a : K, a^3 = a := by decide +kernel

set_option maxHeartbeats 3500000 in
theorem chart_add (p q : Point) (a b c d : K) :
    mul (chart p q a b) (chart p q c d) = chart p q (a+c) (b+d) := by
  obtain ⟨x,y,z,w,r⟩ := p
  obtain ⟨u,v,m,t,s⟩ := q
  have ha := cube a
  have hb := cube b
  have hc := cube c
  have hd := cube d
  simp only [chart, scale, mul, Prod.mk.injEq]
  grind

end ReesPlane

#print axioms ReesPlane.scale
#print axioms ReesPlane.chart
#print axioms ReesPlane.chart_add
