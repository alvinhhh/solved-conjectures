import InnerDefs

/-! A normal form for partial inner maps that uses intersections of three-step tests. -/
namespace InnerCuts
open InnerMatrix
variable {S : Type} [Monoid S]

def unitAt (a x : S) : Prop := a * x = x ∧ x * a = x

def test (g h a : S) : Set S :=
  {x | unitAt (g*h) x ∧ unitAt a (h*x*g)}

/-- Finite intersections of the displayed tests, including the empty intersection. -/
inductive Cut (S : Type) [Monoid S] : Set S → Prop where
  | all : Cut S Set.univ
  | add {D : Set S} (g h a : S) : Cut S D → Cut S (D ∩ test g h a)

def graph (D : Set S) (g h : S) : Graph S :=
  ⟨fun x y => x ∈ D ∧ h*x*g = y⟩

def localPair (D : Set S) (g h : S) : Prop := ∀ x ∈ D, unitAt (g*h) x

def Form (r : Graph S) : Prop :=
  ∃ (D : Set S) (g h : S), Cut S D ∧ localPair D g h ∧ graph D g h = r

private theorem generator (g h : S) : phi g h ∈ Inn S :=
  Submonoid.subset_closure ⟨g,h,rfl⟩

theorem backwards (g h x : S) (p : unitAt (g*h) x) :
    unitAt (h*g) (h*x*g) ∧ g*(h*x*g)*h = x := by
  obtain ⟨a,b⟩ := p
  refine ⟨⟨?_,?_⟩,?_⟩
  · calc
      h*g*(h*x*g) = h*(g*h*x)*g := by simp only [mul_assoc]
      _ = h*x*g := by rw [a]
  · calc
      h*x*g*(h*g) = h*(x*(g*h))*g := by simp only [mul_assoc]
      _ = h*x*g := by rw [b]
  · calc
      g*(h*x*g)*h = (g*h*x)*(g*h) := by simp only [mul_assoc]
      _ = x := by rw [a,b]

theorem slide (g h a x : S) (p : unitAt (g*h) x) (q : unitAt a (h*x*g)) :
    unitAt (g*a*h) x := by
  have u := (backwards g h x p).2
  constructor
  · calc
      g*a*h*x = g*(a*(h*x*g))*h := by
        conv => lhs; rw [mul_assoc (g*a),mul_assoc g]
        have e : h*x*g*h = h*x := by
          rw [mul_assoc (h*x),mul_assoc h,p.2]
        rw [← mul_assoc a (h*x) g]
        simp only [mul_assoc] at e ⊢
        rw [p.2]
      _ = x := by rw [q.1,u]
  · calc
      x*(g*a*h) = g*((h*x*g)*a)*h := by
        rw [← mul_assoc g (h*x*g) a, ← mul_assoc g (h*x) g,
            ← mul_assoc g h x,p.1]
        simp only [mul_assoc]
      _ = x := by rw [q.2,u]

theorem append_one (g h : S) {r : Graph S} (fr : Form r) :
    Form (r * phi g h) := by
  obtain ⟨D,k,l,hd,v,rfl⟩ := fr
  refine ⟨D ∩ test k l (g*h), k*g, h*l, .add _ _ _ hd,?_,?_⟩
  · rintro x ⟨_,p,q⟩
    rw [show k*g*(h*l) = k*(g*h)*l by simp only [mul_assoc]]
    exact slide k l _ _ p q
  · apply Graph.ext
    funext x z
    apply propext
    change ((x ∈ D ∧ unitAt (k*l) x ∧ unitAt (g*h) (l*x*k)) ∧ h*l*x*(k*g) = z) ↔
      ∃ y, (x ∈ D ∧ l*x*k = y) ∧ g*h*y = y ∧ y*(g*h) = y ∧ h*y*g = z
    constructor
    · rintro ⟨⟨hx,_,p,q⟩,hz⟩
      exact ⟨_,⟨hx,rfl⟩,p,q,by simpa only [mul_assoc] using hz⟩
    · rintro ⟨_,⟨hx,rfl⟩,p,q,hz⟩
      exact ⟨⟨hx,v x hx,p,q⟩,by simpa only [mul_assoc] using hz⟩

theorem form_of_mem {r : Graph S} (hr : r ∈ Inn S) : Form r := by
  have step : ∀ q, Form q → Form (q*r) := by
    induction hr using Submonoid.closure_induction with
    | mem t ht =>
      obtain ⟨g,h,rfl⟩ := ht
      exact fun _ hq => append_one g h hq
    | one => exact fun _ p => by simpa using p
    | mul a b _ _ ha hb => exact fun q p => by rw [← mul_assoc]; exact hb _ (ha q p)
  have start : Form (1 : Graph S) := by
    refine ⟨Set.univ,1,1,.all,fun x _ => by simp [unitAt],?_⟩
    apply Graph.ext
    funext x y
    change (x ∈ (Set.univ : Set S) ∧ 1*x*1 = y) = (x=y)
    simp
  simpa using step 1 start

private theorem phi_eq (g h : S) :
    phi g h = graph {x | unitAt (g*h) x} g h := by
  apply Graph.ext
  funext x y
  change (g*h*x=x ∧ x*(g*h)=x ∧ h*x*g=y) = ((g*h*x=x ∧ x*(g*h)=x) ∧ h*x*g=y)
  exact propext and_assoc.symm

theorem cut_id {D : Set S} (hd : Cut S D) : graph D 1 1 ∈ Inn S := by
  induction hd with
  | all =>
    have e : graph (Set.univ : Set S) 1 1 = 1 := by
      apply Graph.ext
      funext x y
      change (x ∈ (Set.univ : Set S) ∧ 1*x*1 = y) = (x=y)
      simp
    rw [e]
    exact (Inn S).one_mem
  | @add D g h a _ ih =>
    have e : graph (D ∩ test g h a) 1 1 =
        graph D 1 1 * (phi g h * (phi a 1 * phi h g)) := by
      apply Graph.ext
      funext x z
      apply propext
      simp only [phi_eq]
      change ((x ∈ D ∧ unitAt (g*h) x ∧ unitAt a (h*x*g)) ∧ 1*x*1=z) ↔
        ∃ w, (x ∈ D ∧ 1*x*1=w) ∧ ∃ y, (unitAt (g*h) w ∧ h*w*g=y) ∧
          ∃ u, (unitAt (a*1) y ∧ 1*y*a=u) ∧ (unitAt (h*g) u ∧ g*u*h=z)
      simp only [one_mul,mul_one]
      constructor
      · rintro ⟨⟨hx,p,q⟩,rfl⟩
        exact ⟨x,⟨hx,rfl⟩,_,⟨p,rfl⟩,_,⟨q,q.2⟩,backwards g h x p⟩
      · rintro ⟨_,⟨hx,rfl⟩,_,⟨p,rfl⟩,_,⟨q,rfl⟩,_,rfl⟩
        exact ⟨⟨hx,p,q⟩,by rw [q.2,(backwards g h x p).2]⟩
    rw [e]
    exact (Inn S).mul_mem ih ((Inn S).mul_mem (generator g h)
      ((Inn S).mul_mem (generator a 1) (generator h g)))

theorem normal_form (r : Graph S) : r ∈ Inn S ↔ Form r := by
  refine ⟨form_of_mem,?_⟩
  rintro ⟨D,g,h,hd,v,rfl⟩
  have e : graph D g h = graph D 1 1 * phi g h := by
    apply Graph.ext
    funext x z
    apply propext
    rw [phi_eq]
    change (x ∈ D ∧ h*x*g=z) ↔ ∃ y, (x ∈ D ∧ 1*x*1=y) ∧ unitAt (g*h) y ∧ h*y*g=z
    simp only [one_mul,mul_one]
    exact ⟨fun p => ⟨x,⟨p.1,rfl⟩,v x p.1,p.2⟩,by rintro ⟨_,⟨hx,rfl⟩,_,e⟩; exact ⟨hx,e⟩⟩
  rw [e]
  exact (Inn S).mul_mem (cut_id hd) (generator g h)

end InnerCuts

#print axioms InnerCuts.unitAt
#print axioms InnerCuts.test
#print axioms InnerCuts.Cut
#print axioms InnerCuts.graph
#print axioms InnerCuts.localPair
#print axioms InnerCuts.Form
#print axioms InnerCuts.backwards
#print axioms InnerCuts.slide
#print axioms InnerCuts.append_one
#print axioms InnerCuts.form_of_mem
#print axioms InnerCuts.cut_id
#print axioms InnerCuts.normal_form
