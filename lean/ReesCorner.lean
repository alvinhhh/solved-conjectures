import ReesNormal

/-!
# The rectangular support case, over an arbitrary group

Rows and columns that vanish identically are allowed. A nonempty
support with no internal hole is a rectangle. Keep all nilpotent
cells or none of them. Membership on the rectangle is given by
a single predicate on the group with the corner tests below.
-/

namespace ReesNormal

variable {I G J : Type} [Group G]
variable {p : J → I → Option G} {T : Space I G J → Prop}
  {i j : I} {l m : J} {a b u v : G}

/-- The predicate A is allowed to be empty. The displayed condition
involves four supported entries, which need not be distinct. -/
structure Criterion (p : J → I → Option G) (A : G → Prop) : Prop where
  rotate : ∀ a b, A (a*b) → A (b*a)
  corners : ∀ i j l m s t u v a b, p l i = some s → p m i = some t →
    p l j = some u → p m j = some v → A (s*a) → A (v*b) → A (t*(a*u*b))

def Describe (p : J → I → Option G) (Z : Prop) (A : G → Prop) : Space I G J → Prop
  | none => Z
  | some (i,a,l) => match p l i with
    | none => Z
    | some s => A (s*a)

def atCell (T : Space I G J → Prop) (j : I) (m : J) (u : G) (x : G) : Prop :=
  T (some (j,u⁻¹*x,m))

theorem Primary.read (t : Primary p T) (mj : p m j = some u)
    (li : p l i = some v) (a : G) :
    T (some (i,a,l)) ↔ atCell T j m u (v*a) := by
  constructor
  · intro e
    have k := t.swap (some (i,a,m)) (some (j,u⁻¹,l)) (by simpa [mul,mj] using e)
    simpa [atCell,mul,li,mul_assoc] using k
  intro e
  have k := t.swap (some (j,u⁻¹*(v*a),l)) (some (i,v⁻¹,m)) (by
    simpa [mul,li] using (show T (some (j,u⁻¹*(v*a),m)) from e))
  simpa [mul,mj,mul_assoc] using k

theorem Primary.describe (t : Primary p T) (mj : p m j = some u) :
    T = Describe p (T none) (atCell T j m u) := by
  funext x
  apply propext
  rcases x with _|⟨i,a,l⟩
  · rfl
  cases e : p l i with
  | some v => simpa [Describe,e] using t.read mj e a
  | none =>
    simp only [Describe,e]
    exact ⟨fun h => by simpa [mul,e] using t.prod h h,
      fun z => t.blanks z mj _ e⟩

theorem Primary.test (t : Primary p T) (mj : p m j = some u) :
    Criterion p (atCell T j m u) := by
  constructor
  · intro x y e
    have k := t.swap (some (j,u⁻¹*x,m)) (some (j,u⁻¹*y,m)) (by
      simpa [atCell,mul,mj,mul_assoc] using e)
    simpa [atCell,mul,mj,mul_assoc] using k
  intro k q r w b c d f x y rk wk rq wq hx hy
  have k₁ := (t.read mj rk x).mpr hx
  have k₂ := (t.read mj wq y).mpr hy
  apply (t.read mj wk _).mp
  simpa [mul,rq] using t.prod k₁ k₂

theorem Primary.parameters (t : Primary p T) (mj : p m j = some u) :
    T none ∨ ∃ x, atCell T j m u x := by
  obtain ⟨x,tx⟩ := t.inhabited
  rcases x with _|⟨k,b,r⟩
  · exact Or.inl tx
  cases h : p r k with
  | none => exact Or.inl (by simpa [mul,h] using t.prod tx tx)
  | some c => exact Or.inr ⟨_,(t.read mj h _).mp tx⟩

variable {A : G → Prop} {Z : Prop}

theorem Criterion.closed (c : Criterion p A) (mj : p m j = some u)
    {x y : G} (e : A x) (f : A y) : A (x*y) := by
  have d := c.corners j j m m u u u u (u⁻¹*x) (u⁻¹*y) mj mj mj mj
    (by simpa only [mul_inv_cancel_left]) (by simpa only [mul_inv_cancel_left])
  simpa only [mul_assoc,mul_inv_cancel_left] using d

theorem Criterion.swap (c : Criterion p A) (x y : Space I G J) :
    Describe p Z A (mul p x y) → Describe p Z A (mul p y x) := by
  rcases x with _|⟨k,b,r⟩ <;> rcases y with _|⟨q,d,w⟩
  · exact id
  · exact id
  · exact id
  cases e : p r q <;> cases f : p w k <;> simp only [mul,e,f,Option.map_some,
    Option.map_none,Describe] <;> try exact id
  rename_i s t
  simpa only [mul_assoc] using c.rotate (t*b) (s*d)

theorem Criterion.prod (c : Criterion p A) (rect : ¬Internal p)
    {x y : Space I G J} (hx : Describe p Z A x) (hy : Describe p Z A y) :
    Describe p Z A (mul p x y) := by
  rcases x with _|⟨k,b,r⟩
  · exact hx
  rcases y with _|⟨q,d,w⟩
  · exact hy
  cases e : p r k with
  | none =>
    have z : Z := by simpa [Describe,e] using hx
    cases g : p r q with
    | none => simpa [mul,g,Describe] using z
    | some v =>
      cases f : p w k with
      | none => simpa [mul,g,f,Describe] using z
      | some t => exact False.elim (rect ⟨k,q,r,w,v,t,e,g,f⟩)
  | some s =>
    cases h : p w q with
    | none =>
      have z : Z := by simpa [Describe,h] using hy
      cases g : p r q with
      | none => simpa [mul,g,Describe] using z
      | some v =>
        cases f : p w k with
        | none => simpa [mul,g,f,Describe] using z
        | some t => exact False.elim (rect ⟨q,k,w,r,t,v,h,f,g⟩)
    | some l₀ =>
      cases g : p r q with
      | none => exact False.elim (rect ⟨q,k,r,w,s,l₀,g,e,h⟩)
      | some v =>
        cases f : p w k with
        | none => exact False.elim (rect ⟨k,q,w,r,l₀,s,f,h,e⟩)
        | some t =>
          have z := c.corners k q r w s t v l₀ b d e f g h
            (by simpa [Describe,e] using hx) (by simpa [Describe,h] using hy)
          simpa [mul,g,f,Describe] using z

theorem rectangle_iff (rect : ¬Internal p) (mj : p m j = some u) :
    Primary p T ↔ ∃ (Z : Prop) (A : G → Prop), (Z ∨ ∃ x, A x) ∧
      Criterion p A ∧ T = Describe p Z A := by
  constructor
  · intro t
    exact ⟨_,_,t.parameters mj,t.test mj,t.describe mj⟩
  rintro ⟨Z,A,h,c,rfl⟩
  refine ⟨?_,fun a b => c.prod rect a b,c.swap⟩
  rcases h with h|⟨x,h⟩
  · exact ⟨none,h⟩
  exact ⟨some (j,u⁻¹*x,m),by simpa [Describe,mj] using h⟩

theorem null_iff (blank : ∀ m j, p m j = none) :
    Primary p T ↔ T none := by
  have zero (x y : Space I G J) : mul p x y = none := by
    rcases x with _|⟨_,_,_⟩ <;> rcases y with _|⟨_,_,_⟩ <;> simp [mul,blank]
  constructor
  · intro t
    obtain ⟨x,h⟩ := t.inhabited
    simpa only [zero] using t.prod h h
  intro z
  exact ⟨⟨none,z⟩,fun _ _ => by rwa [zero],fun _ _ _ => by rwa [zero]⟩

end ReesNormal
