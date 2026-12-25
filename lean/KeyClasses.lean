import KeyLabels

namespace VanReesKey

def mirror (p : Point) : Point := (-p.1,p.2)

def reflection : Point ≃ Point where
  toFun := mirror
  invFun := mirror
  left_inv := by rintro ⟨x,w⟩; simp [mirror]
  right_inv := by rintro ⟨x,w⟩; simp [mirror]

theorem reflect_product (a : F) (p q : Point) :
    model (-a) (reflection p) (reflection q) = reflection (model a p q) := by
  obtain ⟨x,y,z,t⟩ := p
  obtain ⟨u,v,w,h⟩ := q
  simp only [reflection, Equiv.coe_fn_mk, mirror, model, Prod.mk.injEq]
  grind

theorem same_class (k l : Point) (h : k.1 = 0 ↔ l.1 = 0) :
    Isomorphic (key k) (key l) := by
  have alt : ∀ s t : F, (s = 0 ↔ t = 0) → t = s ∨ t = -s := by decide +kernel
  rcases alt k.1 l.1 h with hkl | hkl
  · refine ⟨(label k).symm.trans (label l), ?_⟩
    intro p q
    obtain ⟨x, rfl⟩ := (label k).surjective p
    obtain ⟨y, rfl⟩ := (label k).surjective q
    simp only [Equiv.trans_apply, key_normal, Equiv.symm_apply_apply, hkl]
  · refine ⟨((label k).symm.trans reflection).trans (label l), ?_⟩
    intro p q
    obtain ⟨x, rfl⟩ := (label k).surjective p
    obtain ⟨y, rfl⟩ := (label k).surjective q
    simp only [Equiv.trans_apply, key_normal, Equiv.symm_apply_apply, hkl, reflect_product]

def planarArea (p q r : Point) : F :=
  (q.1-p.1)*(r.2.1-p.2.1)-(q.2.1-p.2.1)*(r.1-p.1)

set_option maxHeartbeats 900000 in
theorem defect (a : F) (p q r : Point) :
    (model a p (model a q (model a p r))).2.2.2 -
      (model a q (model a p (model a q r))).2.2.2 =
    a*(q.1-p.1)*(planarArea p q r)^2 := by
  obtain ⟨x,y,z,t⟩ := p
  obtain ⟨u,v,w,h⟩ := q
  obtain ⟨i,j,k,l⟩ := r
  have hx := cube x
  have hu := cube u
  have hi := cube i
  simp only [model, planarArea]
  grind

def second : Point := (1,0,0,0)
def probe : Point := (0,1,0,0)

theorem row_key (k : Point) : Row (key k) ↔ k.1 = 0 := by
  constructor
  · intro r
    have h := (row_iff (key_stein k)).1 r (label k 0) (label k second) (label k probe)
    simp only [key_normal, Equiv.apply_eq_iff_eq] at h
    have d := defect k.1 0 second probe
    rw [h, sub_self] at d
    have h₁ : second.1 - (0 : Point).1 = 1 := sub_zero _
    have h₂ : planarArea 0 second probe = 1 := by decide +kernel
    rw [h₁, h₂, one_pow, mul_one, mul_one] at d
    exact d.symm
  · intro e
    exact transfer (iso_isotopy (same_class 0 k (by simp [e]))) zero_row

theorem isotopy_iff (k l : Point) :
    Isotopic (key k) (key l) ↔ (k.1 = 0 ↔ l.1 = 0) := by
  constructor
  · rintro ⟨A,B,C,h⟩
    have rev : Isotopic (key l) (key k) := by
      refine ⟨A.symm,B.symm,C.symm,?_⟩
      intro x y
      apply C.injective
      rw [← h, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [← row_key, ← row_key]
    exact ⟨transfer ⟨A,B,C,h⟩, transfer rev⟩
  · exact fun h => iso_isotopy (same_class k l h)

theorem isomorphism_iff (k l : Point) :
    Isomorphic (key k) (key l) ↔ (k.1 = 0 ↔ l.1 = 0) :=
  ⟨fun h => (isotopy_iff k l).1 (iso_isotopy h), same_class k l⟩

end VanReesKey

#print axioms VanReesKey.mirror
#print axioms VanReesKey.reflection
#print axioms VanReesKey.reflect_product
#print axioms VanReesKey.same_class
#print axioms VanReesKey.planarArea
#print axioms VanReesKey.defect
#print axioms VanReesKey.second
#print axioms VanReesKey.probe
#print axioms VanReesKey.row_key
#print axioms VanReesKey.isotopy_iff
#print axioms VanReesKey.isomorphism_iff
