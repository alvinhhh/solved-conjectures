import BandTables

namespace BandTables
open InnerMatrix InnerCuts

variable {X : Type} {S : Submonoid (Function.End X)}

/-- The kernel test on the two sets of lifts works even without constants. -/
def agree (D : Set S) (g h k l : S) : Prop :=
  ∀ x ∈ D, ∀ i, h.val (x.val (g.val i)) = l.val (x.val (k.val i))

theorem graph_eq {D E : Set S} {g h k l : S} :
    graph D g h = graph E k l ↔ D = E ∧ agree D g h k l := by
  constructor
  · intro e
    refine ⟨graph_dom e,fun x hx i => ?_⟩
    have t : (graph D g h).rel x (h*x*g) := ⟨hx,rfl⟩
    rw [e] at t
    exact congrArg (fun z : S => z.val i) t.2.symm
  · rintro ⟨rfl,hv⟩
    apply Graph.ext
    funext x y
    change (x ∈ D ∧ h*x*g=y) = (x ∈ D ∧ l*x*k=y)
    apply propext
    apply and_congr_right
    intro hx
    rw [show h*x*g = l*x*k from Subtype.ext (funext (hv x hx))]

theorem representation (r : Graph S) :
    r ∈ Inn S ↔ ∃ T : Table S, Valid T ∧ decode T = r := by
  rw [normal_form]
  constructor
  · rintro ⟨D,g,h,hd,p,rfl⟩
    exact ⟨_,tab_valid hd p,tab_decode D g h⟩
  · rintro ⟨T,hv,rfl⟩
    obtain ⟨D,g,h,hd,p,rfl⟩ := (valid_iff _).mp hv
    exact ⟨D,g,h,hd,p,(tab_decode _ _ _).symm⟩

/-- Keep the source points whose first output meets the next test. -/
def pull (D E : Set S) (g h : S) : Set S := {x | x ∈ D ∧ h*x*g ∈ E}

theorem graph_mul (D E : Set S) (g h k l : S) :
    graph D g h * graph E k l = graph (pull D E g h) (g*k) (l*h) := by
  apply Graph.ext
  funext x z
  apply propext
  change (∃ y, (x ∈ D ∧ h*x*g=y) ∧ y ∈ E ∧ l*y*k=z) ↔
    ((x ∈ D ∧ h*x*g ∈ E) ∧ l*h*x*(g*k)=z)
  constructor
  · rintro ⟨_,⟨hx,rfl⟩,he,e⟩
    exact ⟨⟨hx,he⟩,by simpa only [mul_assoc] using e⟩
  · rintro ⟨⟨hx,he⟩,e⟩
    exact ⟨_,⟨hx,rfl⟩,he,by simpa only [mul_assoc] using e⟩

theorem product {T U : Table S} {g h k l : S}
    (ht : Cut S T.dom) (hu : Cut S U.dom)
    (ho : outLift T h) (hi : inLift T g) (lo : outLift U l) (ki : inLift U k) :
    Valid (tab (pull T.dom U.dom g h) (g*k) (l*h)) ∧
      decode (tab (pull T.dom U.dom g h) (g*k) (l*h)) = decode T * decode U := by
  have p := (lifts ho hi).2
  have q := (lifts lo ki).2
  have et : decode T = graph T.dom g h :=
    (congrArg decode (lifts ho hi).1).trans (tab_decode _ _ _)
  have eu : decode U = graph U.dom k l :=
    (congrArg decode (lifts lo ki).1).trans (tab_decode _ _ _)
  refine ⟨?_,by rw [tab_decode,et,eu,graph_mul]⟩
  have w := (Inn S).mul_mem
    ((normal_form (graph T.dom g h)).mpr ⟨_,_,_,ht,p,rfl⟩)
    ((normal_form (graph U.dom k l)).mpr ⟨_,_,_,hu,q,rfl⟩)
  rw [graph_mul] at w
  obtain ⟨Z,u,v,hz,_,e⟩ := form_of_mem w
  have hd : Cut S (pull T.dom U.dom g h) := (graph_dom e) ▸ hz
  apply tab_valid hd
  rintro x ⟨hx,hy⟩
  rw [show g*k*(l*h) = g*(k*l)*h by simp only [mul_assoc]]
  exact slide g h _ _ (p _ hx) (q _ hy)

theorem identity (S : Submonoid (Function.End X)) :
    Valid (tab Set.univ (1:S) 1) ∧ decode (tab Set.univ (1:S) 1) = 1 := by
  refine ⟨tab_valid .all (fun x _ => by simp [unitAt]),?_⟩
  rw [tab_decode]
  apply Graph.ext
  funext x y
  change (x ∈ (Set.univ : Set S) ∧ 1*x*1=y) = (x=y)
  simp

/-- Every band, hence also a relatively free band of any rank and in any variety. -/
theorem problem_7_12 [Semigroup X] (hi : ∀ a : X, a*a = a) (r : Graph (endos X)) :
    r ∈ Inn (endos X) ↔ ∃! T : Table (endos X), Valid T ∧ decode T = r :=
  description (band_constants hi) r

end BandTables

#print axioms BandTables.agree
#print axioms BandTables.graph_eq
#print axioms BandTables.representation
#print axioms BandTables.pull
#print axioms BandTables.graph_mul
#print axioms BandTables.product
#print axioms BandTables.identity
#print axioms BandTables.problem_7_12
