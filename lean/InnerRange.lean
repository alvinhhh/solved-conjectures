import InnerCuts

/-! The image of a cut under a local pair is again a cut, with the reversed pair local on it. -/
namespace InnerCuts
open InnerMatrix
variable {S : Type} [Monoid S]

def imageDom (D : Set S) (g h : S) : Set S := {y | ∃ x ∈ D, h*x*g=y}

private theorem mem_image_iff {D : Set S} {g h : S} (p : localPair D g h) (y : S) :
    y ∈ imageDom D g h ↔ unitAt (h*g) y ∧ g*y*h ∈ D := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    have b := backwards g h x (p x hx)
    exact ⟨b.1,by rw [b.2]; exact hx⟩
  · rintro ⟨u,hy⟩
    exact ⟨g*y*h,hy,(backwards h g y u).2⟩

private theorem graph_dom {D E : Set S} {g h k l : S}
    (e : graph D g h = graph E k l) : D = E := by
  have r : ∀ x y, (x ∈ D ∧ h*x*g = y) = (x ∈ E ∧ l*x*k = y) :=
    fun x y => congrFun (congrFun (congrArg Graph.rel e) x) y
  ext x
  constructor
  · intro hx
    exact ((r x (h*x*g)).mp ⟨hx,rfl⟩).1
  · intro hx
    exact ((r x (l*x*k)).mpr ⟨hx,rfl⟩).1

theorem image_cut {D : Set S} {g h : S} (hd : Cut S D) (p : localPair D g h) :
    Cut S (imageDom D g h) := by
  have e : graph (imageDom D g h) h g = phi h g * graph D 1 1 := by
    apply Graph.ext
    funext y z
    apply propext
    change (y ∈ imageDom D g h ∧ g*y*h = z) ↔
      ∃ w, (h*g*y = y ∧ y*(h*g) = y ∧ g*y*h = w) ∧ (w ∈ D ∧ 1*w*1 = z)
    rw [mem_image_iff p]
    simp only [one_mul,mul_one]
    constructor
    · rintro ⟨⟨u,hy⟩,rfl⟩
      exact ⟨_,⟨u.1,u.2,rfl⟩,hy,rfl⟩
    · rintro ⟨_,⟨a,b,rfl⟩,hy,rfl⟩
      exact ⟨⟨⟨a,b⟩,hy⟩,rfl⟩
  have m : graph (imageDom D g h) h g ∈ Inn S := by
    rw [e]
    exact (Inn S).mul_mem (Submonoid.subset_closure ⟨h,g,rfl⟩) (cut_id hd)
  obtain ⟨E,k,l,he,_,q⟩ := form_of_mem m
  rw [← graph_dom q]
  exact he

theorem image_local {D : Set S} {g h : S} (p : localPair D g h) :
    localPair (imageDom D g h) h g := by
  rintro _ ⟨x,hx,rfl⟩
  exact (backwards g h x (p x hx)).1

theorem image_back {D : Set S} {g h : S} (p : localPair D g h) :
    ∀ y ∈ imageDom D g h, g*y*h ∈ D := by
  rintro _ ⟨x,hx,rfl⟩
  rw [(backwards g h x (p x hx)).2]
  exact hx

end InnerCuts

#print axioms InnerCuts.imageDom
#print axioms InnerCuts.image_cut
#print axioms InnerCuts.image_local
#print axioms InnerCuts.image_back
