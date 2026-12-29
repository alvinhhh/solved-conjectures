import Mathlib.Algebra.Group.Basic

/-!
# The extreme values of natural conjugacy

The diagonal clause accounts for the adjoined identity. In either of the
intertwining equations, a witness equal to that identity forces equality.
No unit, local unit, finiteness or regularity assumption is imposed.
-/

namespace ExtremeNatural

variable {S : Type} [Semigroup S]

structure Link (x y g h : S) : Prop where
  right : x*g = g*y
  left : y*h = h*x
  toY : h*x*g = y
  toX : g*y*h = x

def Natural (x y : S) : Prop := x = y ∨ ∃ g h, Link x y g h

def Fixes (e x : S) : Prop := e*x = x ∧ x*e = x

def Rectangular (S : Type) [Semigroup S] : Prop :=
  (∀ x : S, x*x = x) ∧ ∀ x y : S, x*y*x = x

/-- A local identity for x can be factored on both sides of the test element. -/
def LocalCentral (S : Type) [Semigroup S] : Prop :=
  ∀ x a t b : S, Fixes (a*t*b) x → x*t = t*x

variable {x y g h a b : S}

theorem Link.reverse (l : Link x y g h) : Link y x h g :=
  ⟨l.left,l.right,l.toX,l.toY⟩

theorem Link.fixes (l : Link x y g h) : Fixes (g*h) x :=
  ⟨by rw [mul_assoc,← l.left,← mul_assoc,l.toX],
   by rw [← mul_assoc,l.right,l.toX]⟩

theorem rotate (f : Fixes (g*h) x) : Link x (h*x*g) g h := by
  refine ⟨?_,?_,rfl,?_⟩
  · rw [← mul_assoc g,← mul_assoc g,f.1]
  · rw [mul_assoc,mul_assoc h x,f.2]
  · rw [← mul_assoc g,← mul_assoc g,f.1,mul_assoc,f.2]

theorem square_factor (c : Natural x y) (z : ∃ s, x = x*x*s) :
    ∃ t, y = y*y*t := by
  rcases c with rfl|⟨p,q,l⟩
  · exact z
  obtain ⟨s,hs⟩ := z
  refine ⟨q*s*p,?_⟩
  calc
    y = q*x*p := l.toY.symm
    _ = q*(x*x*s)*p := congrArg (fun w => q*w*p) hs
    _ = y*y*(q*s*p) := by
      rw [← mul_assoc q,← mul_assoc q,← l.left,mul_assoc y q,← l.left]
      simp only [mul_assoc]

theorem idem_transport (c : Natural x y) (i : x*x = x) : y*y = y := by
  rcases c with rfl|⟨p,q,l⟩
  · exact i
  calc
    y*y = y*(q*x*p) := congrArg (y*·) l.toY.symm
    _ = y := by rw [← mul_assoc,← mul_assoc,l.left,mul_assoc q x,i,l.toY]

/-- Two one-sided square divisibilities coexist at conjugate elements. -/
theorem local_idempotent (c : ∀ u v : S, Natural u v) (f : Fixes a b) :
    a*a = a := by
  rcases c a b with e|⟨g,h,l⟩
  · subst b
    exact f.1
  have ra : a*g*a = a*g := by rw [l.right,mul_assoc,f.2]
  have la : a*(h*a) = h*a := by rw [← l.left,← mul_assoc,f.1]
  have r : a*g = a*g*(a*g)*h := by rw [mul_assoc (a*g),mul_assoc a g h,l.fixes.2,ra]
  have s : h*a = g*(h*a*(h*a)) := by rw [← mul_assoc,← mul_assoc g,l.fixes.1,la]
  obtain ⟨t,ht⟩ := square_factor (c (a*g) (h*a)) ⟨h,r⟩
  have e : a = h*a*t := by
    calc
      a = g*(h*a) := by rw [← mul_assoc,l.fixes.1]
      _ = g*(h*a*(h*a)*t) := congrArg (g*·) ht
      _ = h*a*t := by rw [← mul_assoc,← s]
  calc
    a*a = a*(h*a*t) := congrArg (a*·) e
    _ = a := by rw [← mul_assoc,la,← e]

theorem all_idempotent (c : ∀ u v : S, Natural u v) (x : S) : x*x = x := by
  rcases c x (x*x) with e|⟨g,h,l⟩
  · exact e.symm
  exact idem_transport (c (g*h) x) (local_idempotent c l.fixes)

theorem band_collapse (i : ∀ u : S, u*u = u) (f : Fixes a b)
    (e : Natural a b) : a = b := by
  rcases e with eq|⟨g,h,l⟩
  · exact eq
  have ga : g*a = a := by
    calc
      g*a = g*(g*b*h) := congrArg (g*·) l.toX.symm
      _ = a := by rw [← mul_assoc,← mul_assoc,i,l.toX]
  have ah : a*h = a := by
    calc
      a*h = g*b*h*h := congrArg (·*h) l.toX.symm
      _ = a := by rw [mul_assoc,i,l.toX]
  calc
    a = g*b*h := l.toX.symm
    _ = g*(a*b*a)*h := by rw [f.1,f.2]
    _ = b := by rw [← mul_assoc g,← mul_assoc g,ga,mul_assoc (a*b),ah,f.1,f.2]

theorem universal_iff :
    (∀ x y : S, Natural x y) ↔ Rectangular S := by
  constructor
  · intro c
    have i := all_idempotent c
    refine ⟨i,fun x y => (band_collapse i ?_ (c x (x*y*x))).symm⟩
    exact ⟨by rw [← mul_assoc,← mul_assoc,i],by rw [mul_assoc (x*y),i]⟩
  rintro ⟨i,j⟩ x y
  right
  refine ⟨x*y,y*x,?_ ,?_,?_,?_⟩
  · rw [← mul_assoc,i,mul_assoc,i]
  · rw [← mul_assoc,i,mul_assoc,i]
  · rw [mul_assoc y x,i,← mul_assoc,mul_assoc y x x,i,j]
  · rw [mul_assoc x y,i,← mul_assoc,mul_assoc x y y,i,j]

theorem diagonal_central (d : ∀ x y : S, Natural x y → x = y) : LocalCentral S := by
  intro x a t b f
  have u : x = t*b*x*a := d _ _ (Or.inr ⟨a,t*b,rotate (by rw [← mul_assoc]; exact f)⟩)
  have v : x = b*x*(a*t) := d _ _ (Or.inr ⟨a*t,b,rotate f⟩)
  calc
    x*t = t*b*x*a*t := congrArg (·*t) u
    _ = t*(b*x*(a*t)) := by simp only [mul_assoc]
    _ = t*x := congrArg (t*·) v.symm

theorem commute_ends (c : LocalCentral S) (f : Fixes (g*h) x) :
    x*g = g*x ∧ x*h = h*x := by
  have a : Fixes (g*h*(g*h)) x :=
    ⟨by rw [mul_assoc (g*h),f.1,f.1],by rw [← mul_assoc x,f.2,f.2]⟩
  exact ⟨c x (g*h) g h (by rw [mul_assoc (g*h) g]; exact a),
    c x g h (g*h) a⟩

theorem central_diagonal (c : LocalCentral S) (l : Link x y g h) : x = y := by
  have u := commute_ends c l.fixes
  have v := commute_ends c l.reverse.fixes
  have a : y*(g*h) = x := by rw [← mul_assoc,v.2,l.toX]
  have b : x*(h*g) = y := by rw [← mul_assoc,u.2,l.toY]
  have d : y*(g*h) = g*h*y := by rw [← mul_assoc,v.2,mul_assoc,v.1,mul_assoc]
  calc
    x = y*(g*h) := a.symm
    _ = g*h*y := d
    _ = g*h*(y*(h*g)) := congrArg (g*h*·) l.reverse.fixes.2.symm
    _ = y := by rw [← mul_assoc (g*h) y,← d,a,b]

theorem diagonal_iff :
    (∀ x y : S, Natural x y → x = y) ↔ LocalCentral S := by
  refine ⟨diagonal_central,?_⟩
  rintro c x y (e|⟨g,h,l⟩)
  · exact e
  exact central_diagonal c l

end ExtremeNatural
