import ExtremeNatural

/-!
# Natural classes from a directed graph on pairs

The identity multiplier is handled by an equality case. Graph vertices
are always pairs of elements of the semigroup, even if it has no identity.
-/

namespace ExtremeNatural

variable {S : Type} [Semigroup S]

inductive Generated (A : S → Prop) : S → Prop where
  | letter {s} : A s → Generated A s
  | product {s t} : Generated A s → Generated A t → Generated A (s*t)

def Generates (A : S → Prop) : Prop := ∀ s, Generated A s

inductive Walk (A : S → Prop) : S → S → S → S → Prop where
  | stay (a b : S) : Walk A a b a b
  | step {s : S} (hs : A s) (a b : S) : Walk A (s*a) b a (b*s)
  | join {x y a b c d} : Walk A x y a b → Walk A a b c d → Walk A x y c d

def Component (A : S → Prop) (x a b : S) : Prop :=
  Walk A x x a b ∧ Walk A a b x x

def LeftClass (x a : S) : Prop := a = x ∨ ∃ u w, u*x = a ∧ w*a = x
def RightClass (x b : S) : Prop := b = x ∨ ∃ v w, x*v = b ∧ b*w = x
def GreenD (x y : S) : Prop := ∃ b, RightClass x b ∧ LeftClass b y

/-- The graph of the projection of the product of the two Green classes. -/
def Projects (x a b y : S) : Prop :=
  (a = x ∧ y = b) ∨ ∃ u, u*x = a ∧ u*b = y

variable {A : S → Prop} {x y a b c d s t z : S}

theorem Walk.compress (p : Walk A x y a b) :
    (x = a ∧ y = b) ∨ ∃ g, x = g*a ∧ b = y*g := by
  induction p with
  | stay => exact Or.inl ⟨rfl,rfl⟩
  | step hs a b => exact Or.inr ⟨_,rfl,rfl⟩
  | join _ _ p q =>
    rcases p with ⟨rfl,rfl⟩|⟨u,p₁,p₂⟩
    · exact q
    rcases q with ⟨rfl,rfl⟩|⟨v,q₁,q₂⟩
    · exact Or.inr ⟨u,p₁,p₂⟩
    exact Or.inr ⟨u*v,by rw [p₁,q₁,mul_assoc],by rw [q₂,p₂,mul_assoc]⟩

theorem Generated.path (h : Generated A s) (a b : S) : Walk A (s*a) b a (b*s) := by
  induction h generalizing a b with
  | letter h => exact Walk.step h a b
  | @product u v _ _ p q =>
    rw [mul_assoc,← mul_assoc b]
    exact (p (v*a) b).join (q a (b*u))

theorem Component.location (h : Component A x a b) : LeftClass x a ∧ RightClass x b := by
  rcases h.1.compress with ⟨rfl,rfl⟩|⟨g,r,s⟩
  · exact ⟨Or.inl rfl,Or.inl rfl⟩
  rcases h.2.compress with ⟨rfl,rfl⟩|⟨k,u,v⟩
  · exact ⟨Or.inl rfl,Or.inl rfl⟩
  exact ⟨Or.inr ⟨k,g,u.symm,r.symm⟩,Or.inr ⟨g,k,s.symm,v.symm⟩⟩

theorem projection_exists (l : LeftClass x a) (b : S) : ∃ y, Projects x a b y := by
  rcases l with e|⟨u,_,e,_⟩
  · exact ⟨b,Or.inl ⟨e,rfl⟩⟩
  exact ⟨u*b,Or.inr ⟨u,e,rfl⟩⟩

theorem projection_right (e : Projects x a b y) (k : x*s = b) : a*s = y := by
  rcases e with ⟨rfl,rfl⟩|⟨u,v,w⟩
  · exact k
  rw [← v,mul_assoc,k,w]

theorem projection_self (e : Projects x a x y) : a = y := by
  rcases e with ⟨rfl,rfl⟩|⟨u,v,w⟩
  · rfl
  exact v.symm.trans w

theorem projection_unique (r : RightClass x b) (e : Projects x a b y)
    (f : Projects x a b z) : y = z := by
  rcases r with rfl|⟨v,_,k,_⟩
  · exact (projection_self e).symm.trans (projection_self f)
  exact (projection_right e k).symm.trans (projection_right f k)

theorem image_green (l : LeftClass x a) (r : RightClass x b) (p : Projects x a b y) :
    GreenD x y := by
  refine ⟨b,r,?_⟩
  rcases l with eq|⟨u,w,hu,hw⟩
  · exact Or.inl (projection_unique r p (Or.inl ⟨eq,rfl⟩))
  have k : y = u*b := projection_unique r p (Or.inr ⟨u,hu,rfl⟩)
  refine Or.inr ⟨u,w,k.symm,?_⟩
  rw [k]
  rcases r with rfl|⟨v,_,rfl,_⟩
  · rw [hu,hw]
  rw [← mul_assoc u,hu,← mul_assoc w,hw]

theorem green_image (h : GreenD x y) :
    ∃ a b, LeftClass x a ∧ RightClass x b ∧ Projects x a b y := by
  obtain ⟨b,r,l⟩ := h
  rcases l with rfl|⟨u,w,k,j⟩
  · exact ⟨x,y,Or.inl rfl,r,Or.inl ⟨rfl,rfl⟩⟩
  refine ⟨u*x,b,Or.inr ⟨u,w,rfl,?_⟩,r,Or.inr ⟨u,rfl,k⟩⟩
  rcases r with rfl|⟨_,v,_,e⟩
  · rw [k,j]
  calc
    w*(u*x) = w*(u*(b*v)) := congrArg (fun a => w*(u*a)) e.symm
    _ = x := by rw [← mul_assoc u,k,← mul_assoc,j,e]

theorem component_image (c : Component A x a b) (p : Projects x a b y) : Natural x y := by
  rcases c.1.compress with ⟨rfl,rfl⟩|⟨g,k,j⟩
  · exact Or.inl (projection_self p)
  rcases c.2.compress with ⟨rfl,rfl⟩|⟨h,m,n⟩
  · exact Or.inl (projection_self p)
  have f : Fixes (g*h) x :=
    ⟨by rw [mul_assoc,← m,← k],by rw [← mul_assoc,← j,← n]⟩
  have e : h*x*g = y := by rw [← m]; exact projection_right p j.symm
  exact Or.inr ⟨g,h,e ▸ rotate f⟩

theorem image_component (gen : Generates A) (c : Natural x y) :
    ∃ a b, Component A x a b ∧ Projects x a b y := by
  rcases c with rfl|⟨g,h,k⟩
  · exact ⟨x,x,⟨Walk.stay x x,Walk.stay x x⟩,Or.inl ⟨rfl,rfl⟩⟩
  refine ⟨h*x,x*g,⟨?_,?_⟩,Or.inr ⟨h,rfl,by rw [← mul_assoc,k.toY]⟩⟩
  · have w := (gen g).path (h*x) x
    rw [← mul_assoc,k.fixes.1] at w
    exact w
  have w := (gen h).path x (x*g)
  rw [mul_assoc,k.fixes.2] at w
  exact w

theorem graph_formula (gen : Generates A) (x y : S) :
    Natural x y ↔ ∃ a b, Component A x a b ∧ Projects x a b y :=
  ⟨image_component gen,fun ⟨_,_,c,p⟩ => component_image c p⟩

theorem green_formula (x y : S) :
    GreenD x y ↔ ∃ a b, LeftClass x a ∧ RightClass x b ∧ Projects x a b y :=
  ⟨green_image,fun ⟨_,_,l,r,p⟩ => image_green l r p⟩

def HitsEveryFibre (A : S → Prop) (x : S) : Prop :=
  ∀ a b y, LeftClass x a → RightClass x b → Projects x a b y →
    ∃ u v, Component A x u v ∧ Projects x u v y

theorem fibre_test (gen : Generates A) (x : S) :
    HitsEveryFibre A x ↔ ∀ y, Natural x y ↔ GreenD x y := by
  constructor
  · intro h y
    rw [graph_formula gen,green_formula]
    exact ⟨fun ⟨a,b,c,p⟩ => ⟨a,b,c.location.1,c.location.2,p⟩,
      fun ⟨a,b,l,r,p⟩ => h a b y l r p⟩
  intro h a b y l r p
  exact image_component gen ((h y).mpr (image_green l r p))

end ExtremeNatural
