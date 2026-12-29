import ExtremeFinite

/-!
# A three-edge test for natural conjugacy

Only one transport per idempotent and the local group actions are needed.
The union of all these partial maps has at most twice as many maps as
elements in the monoid. Connected components therefore suffice to compute
all natural classes from a finite multiplication table.
-/

namespace ExtremeNatural

variable {T : Type} [Monoid T] {e f d p q a b x y z : T}

structure Arrow (e f p q : T) : Prop where
  left : e*p = p
  right : q*e = q
  src : p*q = e
  dst : q*p = f

theorem Arrow.flip (u : Arrow e f p q) : Arrow f e q p := by
  exact ⟨by rw [← u.dst,mul_assoc,u.src,u.right],
    by rw [← u.dst,← mul_assoc,u.src,u.left],u.dst,u.src⟩

theorem Arrow.idem (u : Arrow e f p q) : e*e = e := by
  calc e*e = e*(p*q) := by rw [u.src]
       _ = e := by rw [← mul_assoc,u.left,u.src]

theorem Arrow.comp (u : Arrow e f p q) (v : Arrow f d a b) :
    Arrow e d (p*a) (b*q) := by
  exact ⟨by rw [← mul_assoc,u.left],by rw [mul_assoc,u.right],
    by rw [mul_assoc,← mul_assoc a,v.src,← mul_assoc,u.flip.right,u.src],
    by rw [mul_assoc,← mul_assoc q,u.dst,v.left,v.dst]⟩

theorem Arrow.loop_unique (u : Arrow e e p q) (v : Arrow f f p b) :
    e = f ∧ q = b := by
  have t : e = f := by
    calc e = q*(p*f) := by rw [v.flip.right,u.dst]
         _ = e*f := by rw [← mul_assoc,u.dst]
         _ = f := by rw [← v.src,← mul_assoc,u.left,v.src]
  subst f
  exact ⟨rfl,by rw [← u.right,← v.src,← mul_assoc,u.dst,v.flip.left]⟩

structure Move (e f p q x y : T) : Prop where
  arrow : Arrow e f p q
  fixed : Fixes e x
  value : q*x*p = y

theorem Move.link (m : Move e f p q x y) : Link x y p q := by
  rw [← m.value]
  exact rotate (by rw [m.arrow.src]; exact m.fixed)

theorem Move.flip (m : Move e f p q x y) : Move f e q p y x :=
  ⟨m.arrow.flip,by rw [← m.arrow.dst]; exact m.link.reverse.fixes,m.link.toX⟩

theorem Move.comp (m : Move e f p q x y) (n : Move f d a b y z) :
    Move e d (p*a) (b*q) x z :=
  ⟨m.arrow.comp n.arrow,m.fixed,by rw [← mul_assoc, mul_assoc b q,
    mul_assoc b (q*x),m.value,n.value]⟩

theorem Link.chain (l : Link x y p q) (r : Link y z a b) : Link x z (p*a) (b*q) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [← mul_assoc,l.right,mul_assoc,r.right,mul_assoc]
  · rw [← mul_assoc,r.left,mul_assoc,l.left,mul_assoc]
  · rw [← mul_assoc, mul_assoc b q, mul_assoc b (q*x), l.toY, r.toY]
  · rw [← mul_assoc,mul_assoc p a,mul_assoc p (a*z),r.toX,l.toX]

structure Atlas (T : Type) [Monoid T] where
  centre : T → T
  out : T → T
  back : T → T
  valid : ∀ e, e*e = e → Arrow e (centre e) (out e) (back e)
  agree : ∀ {e f p q}, Arrow e f p q → centre e = centre f

theorem atlas_exists (T : Type) [Monoid T] : Nonempty (Atlas T) := by
  classical
  let targets (e : T) : Set T := {f | ∃ p q, Arrow e f p q}
  let pick (s : Set T) : T := if h : s.Nonempty then h.choose else 1
  let centre (e : T) := pick (targets e)
  have choices (e : T) : ∃ p q, e*e = e → Arrow e (centre e) p q := by
    by_cases i : e*e = e
    · have h : (targets e).Nonempty := ⟨e,e,e,i,i,i,i⟩
      have k : centre e ∈ targets e := by
        unfold centre pick
        rw [dite_eq_left h]
        exact h.choose_spec
      obtain ⟨p,q,j⟩ := k
      exact ⟨p,q,fun _ => j⟩
    exact ⟨1,1,fun r => (i r).elim⟩
  let out := fun e => (choices e).choose
  let back := fun e => (choices e).choose_spec.choose
  have good : ∀ e, e*e = e → Arrow e (centre e) (out e) (back e) :=
    fun e => (choices e).choose_spec.choose_spec
  refine ⟨⟨centre,out,back,good,?_⟩⟩
  intro e f p q a
  apply congrArg pick
  apply Set.ext
  intro d
  constructor
  · rintro ⟨r,s,j⟩
    exact ⟨q*r,s*p,a.flip.comp j⟩
  rintro ⟨r,s,j⟩
  exact ⟨p*r,s*q,a.comp j⟩

def ChartStep (A : Atlas T) (x y : T) : Prop :=
  ∃ e, Move e (A.centre e) (A.out e) (A.back e) x y

def GroupStep (x y : T) : Prop :=
  ∃ d a b, Move d d a b x y

theorem three_steps [Finite T] (A : Atlas T) (x y : T) :
    Natural x y ↔ ∃ u v, ChartStep A x u ∧ GroupStep u v ∧ ChartStep A y v := by
  constructor
  · intro t
    obtain ⟨e,k⟩ := support_exists x
    obtain ⟨p,q,⟨j,l,r⟩,s⟩ := (class_formula k y).mp t
    have m : Move e (q*p) p q x y := ⟨⟨j,l,r,rfl⟩,k.fix,s⟩
    have left : Move e (A.centre e) (A.out e) (A.back e) x (A.back e*x*A.out e) :=
      ⟨A.valid e k.idem,k.fix,rfl⟩
    have right : Move (q*p) (A.centre (q*p)) (A.out (q*p)) (A.back (q*p)) y
        (A.back (q*p)*y*A.out (q*p)) :=
      ⟨A.valid _ m.arrow.flip.idem,m.flip.fixed,rfl⟩
    have mid := (left.flip.comp m).comp right
    rw [← A.agree m.arrow] at mid
    exact ⟨_,_,⟨_,left⟩,⟨_,_,_,mid⟩,⟨_,right⟩⟩
  rintro ⟨u,v,⟨e,l⟩,⟨d,a,b,m⟩,⟨f,r⟩⟩
  exact Or.inr ⟨_,_,(l.link.chain m.link).chain r.link.reverse⟩

end ExtremeNatural
