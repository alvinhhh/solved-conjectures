import InnerRange
import BandBasis
import BandProduct

/-! The two coordinate maps have to lift simultaneously, in opposite directions. -/
namespace BandTables
open InnerMatrix InnerCuts

variable {X : Type} {S : Submonoid (Function.End X)}
variable {D E : Set S} {g h : S}

def carries (D E : Set S) (g h : S) : Prop :=
  (∀ a ∈ hull D, h.val a ∈ hull E) ∧ ∀ i j, ker E i j → ker D (g.val i) (g.val j)

/-- Mutually inverse maps on the hulls and mutually inverse maps on the quotients. -/
def square (D E : Set S) (g h : S) : Prop :=
  carries D E g h ∧ carries E D h g ∧
    (∀ a ∈ hull D, g.val (h.val a) = a) ∧ (∀ b ∈ hull E, h.val (g.val b) = b) ∧
    (∀ i, ker D (g.val (h.val i)) i) ∧ (∀ i, ker E (h.val (g.val i)) i)

theorem square_swap (p : square D E g h) : square E D h g := by
  obtain ⟨a,b,c,d,e,f⟩ := p
  exact ⟨b,a,d,c,f,e⟩

theorem square_local (p : square D E g h) : localPair D g h := by
  intro x hx
  refine ⟨Subtype.ext (funext fun i => ?_), Subtype.ext (funext fun i => ?_)⟩
  · exact p.2.2.1 _ (support_hull D ⟨x,hx,i,rfl⟩)
  · exact p.2.2.2.2.1 i x hx

theorem carries_to (he : Cut S E) (p : carries D E g h) (x : S) (hx : x ∈ D) :
    h*x*g ∈ E := by
  rw [hull_recover he]
  exact ⟨fun i => p.1 _ (support_hull D ⟨x,hx,g.val i,rfl⟩),
    fun i j e => congrArg h.val (p.2 i j e x hx)⟩

theorem square_image (hd : Cut S D) (he : Cut S E) (p : square D E g h) :
    imageDom D g h = E := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact carries_to he p.1 x hx
  · intro hy
    exact ⟨g*y*h,carries_to hd p.2.1 y hy,
      (backwards h g y (square_local (square_swap p) y hy)).2⟩

private theorem ker_unit (p : localPair D g h) (i : X) :
    ker D (g.val (h.val i)) i :=
  fun x hx => congrArg (fun t : S => t.val i) (p x hx).2

private theorem transports (p : localPair D g h) (m : ∀ x ∈ D, h*x*g ∈ E) :
    carries D E g h :=
  ⟨hull_transport p m, ker_transport p m⟩

theorem image_square (p : localPair D g h) : square D (imageDom D g h) g h := by
  have q := image_local p
  exact ⟨transports p (fun x hx => ⟨x,hx,rfl⟩),transports q (image_back p),
    hull_unit p,hull_unit q,ker_unit p,ker_unit q⟩

theorem classification (r : Graph S) :
    r ∈ Inn S ↔ ∃ (D E : Set S) (g h : S), Cut S D ∧ Cut S E ∧
      square D E g h ∧ graph D g h = r := by
  rw [normal_form]
  constructor
  · rintro ⟨D,g,h,hd,p,rfl⟩
    exact ⟨D,_,g,h,hd,image_cut hd p,image_square p,rfl⟩
  · rintro ⟨D,E,g,h,hd,_,p,rfl⟩
    exact ⟨D,g,h,hd,square_local p,rfl⟩

/-- The intermediate fiber is pulled back before restricting the coordinate maps. -/
theorem square_product {U V : Set S} {k l : S}
    (hd : Cut S D) (hu : Cut S U) (p : square D E g h) (q : square U V k l) :
    let P := pull D U g h
    Cut S P ∧ Cut S (imageDom P (g*k) (l*h)) ∧
      square P (imageDom P (g*k) (l*h)) (g*k) (l*h) ∧
      graph D g h * graph U k l = graph P (g*k) (l*h) := by
  have a := square_local p
  have b := square_local q
  have w := (Inn S).mul_mem
    ((normal_form (graph D g h)).mpr ⟨_,_,_,hd,a,rfl⟩)
    ((normal_form (graph U k l)).mpr ⟨_,_,_,hu,b,rfl⟩)
  rw [graph_mul] at w
  obtain ⟨Z,u,v,hz,_,e⟩ := form_of_mem w
  have hp : Cut S (pull D U g h) := (graph_eq.mp e).1 ▸ hz
  have c : localPair (pull D U g h) (g*k) (l*h) := by
    rintro x ⟨hx,hy⟩
    rw [show g*k*(l*h) = g*(k*l)*h by simp only [mul_assoc]]
    exact slide g h _ _ (a _ hx) (b _ hy)
  exact ⟨hp,image_cut hp c,image_square c,graph_mul _ _ _ _ _ _⟩

end BandTables

#print axioms BandTables.carries
#print axioms BandTables.square
#print axioms BandTables.square_swap
#print axioms BandTables.square_local
#print axioms BandTables.carries_to
#print axioms BandTables.square_image
#print axioms BandTables.image_square
#print axioms BandTables.classification
#print axioms BandTables.square_product
