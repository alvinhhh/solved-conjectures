import Mathlib.Algebra.Group.Basic

/-!
# Primary-normal subsemigroups of Rees zero-matrix semigroups

An internal hole is a zero entry with a nonzero in both its row and
its column. No finiteness or regularity assumption on the other rows
or columns is needed. Primary saturation uses the ambient factors.
Using an adjoined identity would add only trivial tests.
-/

namespace ReesNormal

abbrev Space (I G J : Type) := Option (I × G × J)

variable {I G J : Type} [Group G]

def mul (p : J → I → Option G) : Space I G J → Space I G J → Space I G J
  | some (i,a,l), some (j,b,m) => (p l j).map fun c => (i,a*c*b,m)
  | _, _ => none

def Nil (p : J → I → Option G) : Space I G J → Prop
  | none => True
  | some (i,_,l) => p l i = none

/-- No two-by-two rectangle with opposite blank and opposite filled corners. -/
def Ferrers (p : J → I → Option G) : Prop :=
  ∀ i j l m, p l i = none → p m j = none → p l j ≠ none → p m i = none

def Internal (p : J → I → Option G) : Prop :=
  ∃ (i j : I) (l m : J) (u v : G), p l i = none ∧ p l j = some u ∧ p m i = some v

def Regular (p : J → I → Option G) : Prop :=
  (∀ l, ∃ j u, p l j = some u) ∧ ∀ i, ∃ m v, p m i = some v

structure Primary (p : J → I → Option G) (T : Space I G J → Prop) : Prop where
  inhabited : ∃ x, T x
  prod : ∀ {x y}, T x → T y → T (mul p x y)
  swap : ∀ x y, T (mul p x y) → T (mul p y x)

variable {p : J → I → Option G} {T : Space I G J → Prop}
  {i j : I} {l m : J} {a b u v : G}

theorem assoc (p : J → I → Option G) (x y z : Space I G J) :
    mul p (mul p x y) z = mul p x (mul p y z) := by
  rcases x with _|⟨i,a,l⟩
  · rfl
  rcases y with _|⟨j,b,m⟩
  · rfl
  rcases z with _|⟨k,c,r⟩
  · cases h : p l j <;> simp [mul,h]
  cases h : p l j <;> cases e : p m k <;> simp [mul,h,e,mul_assoc]

theorem nil_iff (p : J → I → Option G) (x : Space I G J) :
    Nil p x ↔ mul p x x = none := by
  rcases x with _|⟨i,a,l⟩
  · exact iff_of_true trivial rfl
  cases h : p l i <;> simp [Nil,mul,h]

theorem Nil.swap (p : J → I → Option G) (x y : Space I G J) :
    Nil p (mul p x y) → Nil p (mul p y x) := by
  rcases x with _|⟨i,a,l⟩ <;> rcases y with _|⟨j,b,m⟩
  · exact fun _ => trivial
  · exact fun _ => trivial
  · exact fun _ => trivial
  cases h : p l j <;> cases e : p m i <;> simp [mul,Nil,h,e]

theorem nil_primary : Primary p (Nil p) ↔ Ferrers p := by
  constructor
  · intro t i j l m il jm lj
    obtain ⟨u,hu⟩ : ∃ u, p l j = some u := by
      cases e : p l j with
      | none => exact False.elim (lj e)
      | some u => exact ⟨u,rfl⟩
    have z := t.prod (x := some (i,1,l)) (y := some (j,1,m)) il jm
    simpa [mul,hu,Nil] using z
  intro f
  refine ⟨⟨none,trivial⟩,?_,Nil.swap p⟩
  rintro (_|⟨i,a,l⟩) (_|⟨j,b,m⟩) x y
  · trivial
  · trivial
  · trivial
  cases h : p l j with
  | none => simp [mul,h,Nil]
  | some u =>
    have e := f i j l m x y (by simp [h])
    simpa [mul,h,Nil] using e

/-- A supported element forces occupancy at every nonzero matrix entry. -/
theorem Primary.travel (t : Primary p T) (e : T (some (i,a,l)))
    (li : p l i = some b) (mj : p m j = some u) :
    ∃ c, T (some (j,c,m)) := by
  have w := t.swap (some (i,a,m)) (some (j,u⁻¹,l)) (by simpa [mul,mj] using e)
  exact ⟨u⁻¹*b*a,by simpa [mul,li] using w⟩

/-- One nonzero matrix entry allows every unsupported element to be
cut so that reversing the factors gives zero. -/
theorem Primary.blanks (t : Primary p T) (z : T none) (mj : p m j = some u)
    (x : Space I G J) (hx : Nil p x) : T x := by
  rcases x with _|⟨i,a,l⟩
  · exact z
  change p l i = none at hx
  have w := t.swap (some (j,u⁻¹,l)) (some (i,a,m)) (by simpa [mul,hx] using z)
  simpa [mul,mj] using w

theorem Primary.zero (t : Primary p T) (hole : Internal p) : T none := by
  obtain ⟨x,hx⟩ := t.inhabited
  rcases x with _|⟨k,a,r⟩
  · exact hx
  cases hr : p r k with
  | none => simpa [mul,hr] using t.prod hx hx
  | some b =>
    obtain ⟨i,j,l,m,u,v,h,e,f⟩ := hole
    obtain ⟨c,hc⟩ := t.travel hx hr e
    obtain ⟨d,hd⟩ := t.travel hx hr f
    simpa [mul,h] using t.prod hc hd

/-- The variable middle label in one complete blank cell can be sent
to every other cell by two fixed multiplications. -/
theorem fill (t : Primary p T) (hole : Internal p)
    (occ : ∀ (j : I) (m : J), ∃ c, T (some (j,c,m))) : ∀ x, T x := by
  rintro (_|⟨k,a,r⟩)
  · exact t.zero hole
  obtain ⟨i,j,l,m,u,v,h,e,f⟩ := hole
  obtain ⟨c,hc⟩ := occ k m
  obtain ⟨d,hd⟩ := occ j r
  let b := (c*v)⁻¹ * a * (u*d)⁻¹
  have mid := t.blanks (t.zero ⟨i,j,l,m,u,v,h,e,f⟩) e (some (i,b,l)) h
  have z := t.prod (t.prod hc mid) hd
  have key : c*v*b*u*d = a := by
    unfold b
    rw [mul_assoc _ u d,← mul_assoc (c*v),← mul_assoc (c*v),mul_inv_cancel,one_mul,
      inv_mul_cancel_right]
  simpa only [mul,f,e,Option.map_some,key] using z

theorem Primary.full (t : Primary p T) (hole : Internal p)
    (hx : T (some (i,a,l))) (li : p l i = some b) : ∀ x, T x := by
  apply fill t hole
  intro j m
  cases e : p m j with
  | some u => exact t.travel hx li e
  | none => exact ⟨1,t.blanks (t.zero hole) li _ e⟩

theorem primary_iff (hole : Internal p) :
    Primary p T ↔ (∀ x, T x) ∨ (Ferrers p ∧ T = Nil p) := by
  constructor
  · intro t
    by_cases h : ∀ x, T x
    · exact Or.inl h
    have eq : T = Nil p := by
      funext x
      apply propext
      constructor
      · intro hx
        rcases x with _|⟨i,a,l⟩
        · trivial
        cases e : p l i with
        | none => exact e
        | some b => exact False.elim (h (t.full hole hx e))
      have zero := t.zero hole
      obtain ⟨_,_,_,_,_,_,_,e,_⟩ := hole
      exact t.blanks zero e _
    exact Or.inr ⟨nil_primary.mp (eq ▸ t),eq⟩
  rintro (h|⟨f,rfl⟩)
  · exact ⟨⟨none,h _⟩,fun _ _ => h _,fun _ _ _ => h _⟩
  exact nil_primary.mpr f

theorem regular_iff (r : Regular p) (blank : ∃ l i, p l i = none) :
    Primary p T ↔ (∀ x, T x) ∨ (Ferrers p ∧ T = Nil p) := by
  obtain ⟨l,i,h⟩ := blank
  obtain ⟨j,u,e⟩ := r.1 l
  obtain ⟨m,v,f⟩ := r.2 i
  exact primary_iff ⟨i,j,l,m,u,v,h,e,f⟩

end ReesNormal
