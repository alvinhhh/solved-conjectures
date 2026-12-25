import ChainSlices

namespace ChainSlices
open InnerMatrix

variable {S X : Type} [Monoid S] (M : Family S X) {g h a b u : S}

theorem reverse (e : (phi g h).rel a b) : (phi h g).rel b a := by
  obtain ⟨l,r,rfl⟩ := e
  refine ⟨?_,?_,?_⟩
  · calc
      _ = h * (g*h*a) * g := by simp only [mul_assoc]
      _ = _ := by rw [l]
  · calc
      _ = h * (a*(g*h)) * g := by simp only [mul_assoc]
      _ = _ := by rw [r]
  · calc
      _ = (g*h*a)*(g*h) := by simp only [mul_assoc]
      _ = a := by rw [l,r]

/-- The two domain equations make the middle label recoverable. -/
theorem move (e : (phi g h).rel a b) (p : Part M a u) :
    ∃ v, (phi g h).rel u v ∧ Part M b v := by
  obtain ⟨l,r,rfl⟩ := e
  have hu := (fixes_parts M (g*h) a).mp ⟨l,r⟩ u p
  refine ⟨h*u*g,⟨hu.1,hu.2,rfl⟩,?_⟩
  obtain ⟨i,j,hij,cut⟩ := p
  have fix := (fixes_iff M (g*h) a).mp ⟨l,r⟩
  obtain ⟨⟨k,hik,hkj⟩,hjj⟩ := (fix i j).mp hij
  obtain ⟨s,_,hsk⟩ := (M.product _ _ _ _).mp hik
  obtain ⟨t,hjt,htj⟩ := (M.product _ _ _ _).mp hjj
  refine ⟨s,t,(M.product _ _ _ _).mpr ⟨j,(M.product _ _ _ _).mpr
    ⟨k,hsk,hkj⟩,hjt⟩,?_⟩
  intro x y
  constructor
  · intro hxy
    obtain ⟨d,hd,hdy⟩ := (M.product _ _ _ _).mp hxy
    obtain ⟨c,hc,hcd⟩ := (M.product _ _ _ _).mp hd
    obtain ⟨hac,rfl⟩ := (cut _ _).mp hcd
    exact ⟨(M.product _ _ _ _).mpr ⟨_,(M.product _ _ _ _).mpr ⟨_,hc,hac⟩,hdy⟩,
      M.single hdy hjt⟩
  · rintro ⟨hxy,rfl⟩
    obtain ⟨d,hd,hdy⟩ := (M.product _ _ _ _).mp hxy
    obtain ⟨c,hc,hcd⟩ := (M.product _ _ _ _).mp hd
    have hdd := ((fix _ _).mp hcd).2
    have htd := (M.product _ _ _ _).mp hdd
    obtain ⟨w,hdw,hwd⟩ := htd
    obtain rfl := M.single hdw hdy
    exact (M.product _ _ _ _).mpr ⟨_,(M.product _ _ _ _).mpr
      ⟨_,hc,(cut _ _).mpr ⟨hcd,M.single hwd htj⟩⟩,hdy⟩

structure Transfer (G : Graph S) : Prop where
  single : ∀ {x y z}, G.rel x y → G.rel x z → y = z
  total : ∀ {x}, (∀ u, Part M x u → ∃ v, G.rel u v) → ∃ y, G.rel x y
  left : ∀ {x y u}, G.rel x y → Part M x u → ∃ v, G.rel u v ∧ Part M y v
  right : ∀ {x y v}, G.rel x y → Part M y v → ∃ u, G.rel u v ∧ Part M x u

theorem generator (g h : S) : Transfer M (phi g h) := by
  refine ⟨fun e d => e.2.2.symm.trans d.2.2,?_,fun e p => move M e p,?_⟩
  · intro x hx
    have a : Fixes (g*h) x := by
      apply (fixes_parts M _ _).mpr
      intro u hu
      obtain ⟨v,k⟩ := hx u hu
      exact ⟨k.1,k.2.1⟩
    exact ⟨_,a.1,a.2,rfl⟩
  · intro x y v e p
    obtain ⟨u,k,q⟩ := move M (reverse e) p
    exact ⟨u,reverse k,q⟩

variable {M} {G H : Graph S}

theorem Transfer.mul (g : Transfer M G) (h : Transfer M H) : Transfer M (G*H) := by
  constructor
  · rintro x y z ⟨a,xa,ay⟩ ⟨b,xb,bz⟩
    obtain rfl := g.single xa xb
    exact h.single ay bz
  · intro x hx
    have hG : ∀ u, Part M x u → ∃ v, G.rel u v := by
      intro u hu
      obtain ⟨_,v,e,_⟩ := hx u hu
      exact ⟨v,e⟩
    obtain ⟨y,e⟩ := g.total hG
    have hH : ∀ v, Part M y v → ∃ w, H.rel v w := by
      intro v hv
      obtain ⟨u,k,p⟩ := g.right e hv
      obtain ⟨w,b,t,q⟩ := hx u p
      obtain rfl := g.single k t
      exact ⟨w,q⟩
    obtain ⟨z,j⟩ := h.total hH
    exact ⟨z,y,e,j⟩
  · rintro x z u ⟨y,e,k⟩ p
    obtain ⟨v,a,q⟩ := g.left e p
    obtain ⟨w,b,t⟩ := h.left k q
    exact ⟨w,⟨v,a,b⟩,t⟩
  · rintro x z w ⟨y,e,k⟩ p
    obtain ⟨v,b,q⟩ := h.right k p
    obtain ⟨u,a,t⟩ := g.right e q
    exact ⟨u,⟨v,a,b⟩,t⟩

theorem transfer (M : Family S X) (h : G ∈ Inn S) : Transfer M G := by
  induction h using Submonoid.closure_induction with
  | mem r e =>
    obtain ⟨g,h,rfl⟩ := e
    exact generator M g h
  | one =>
    constructor
    · exact fun e t => Eq.trans (Eq.symm e) t
    · exact fun {_} _ => ⟨_,rfl⟩
    · intro a b u e p
      change a = b at e
      exact ⟨u,rfl,e ▸ p⟩
    · intro a b u e p
      change a = b at e
      exact ⟨u,rfl,e.symm ▸ p⟩
  | mul _ _ _ _ a b => exact a.mul b

end ChainSlices

#print axioms ChainSlices.reverse
#print axioms ChainSlices.move
#print axioms ChainSlices.Transfer
#print axioms ChainSlices.generator
#print axioms ChainSlices.Transfer.mul
#print axioms ChainSlices.transfer
