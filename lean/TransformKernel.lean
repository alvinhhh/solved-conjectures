import TransformCode

namespace TransformCode
open InnerMatrix
variable {X : Type} {S : Submonoid (Function.End X)}

/-- The values actually attained in the domain. -/
def support (T : Code S) : Set X := {a | ∃ x, Fits T x ∧ ∃ i, x.val i = a}

/-- Pairs of positions indistinguishable on the domain. -/
def kernel (T : Code S) (i j : X) : Prop := ∀ x, Fits T x → x.val i = x.val j

/-- Two simultaneous observations, restricted to the submonoid. -/
def pair (T : Code S) (i j a b : X) : Prop :=
  ∃ x, Fits T x ∧ x.val i = a ∧ x.val j = b

def agrees (T U : Code S) : Prop :=
  support T = support U ∧ kernel T = kernel U ∧
    ∀ i a b, pair T (T.g.val i) (U.g.val i) a b → T.h.val a = U.h.val b

def sameDomain (T U : Code S) : Prop := ∀ x, Fits T x ↔ Fits U x

theorem support_le (T : Code S) : support T ⊆ T.A := by
  rintro _ ⟨x,hx,i,rfl⟩
  exact hx.1 i

theorem fits_of (T U : Code S) (ha : support T = support U) (hr : kernel T = kernel U)
    (x : S) (hx : Fits T x) : Fits U x := by
  constructor
  · intro i
    apply support_le
    rw [← ha]
    exact ⟨x,hx,i,rfl⟩
  · intro i j e
    have h : kernel U i j := fun _ hy => hy.2 _ _ e
    rw [← hr] at h
    exact h x hx

theorem same_iff (T U : Code S) :
    sameDomain T U ↔ support T = support U ∧ kernel T = kernel U := by
  constructor
  · intro h
    constructor
    · ext a
      exact exists_congr fun x => and_congr_left' (h x)
    · funext i j
      exact propext ⟨fun k x p => k x ((h x).mpr p),fun k x p => k x ((h x).mp p)⟩
  · rintro ⟨ha,hr⟩ x
    exact ⟨fits_of T U ha hr x,fits_of U T ha.symm hr.symm x⟩

theorem read_iff (T U : Code S) :
    read T = read U ↔ sameDomain T U ∧ ∀ x, Fits T x → act T x = act U x := by
  constructor
  · intro e
    have l (x : S) (hx : Fits T x) : (read U).rel x (act T x) := by
      rw [← e]
      exact ⟨hx,rfl⟩
    have r (x : S) (hx : Fits U x) : (read T).rel x (act U x) := by
      rw [e]
      exact ⟨hx,rfl⟩
    exact ⟨fun x => ⟨fun p => (l x p).1,fun p => (r x p).1⟩,fun x p => (l x p).2.symm⟩
  · rintro ⟨h,k⟩
    apply Graph.ext
    funext x y
    exact propext ⟨fun p => ⟨(h x).mp p.1,(k x p.1).symm.trans p.2⟩,
      fun p => ⟨(h x).mpr p.1,(k x ((h x).mpr p.1)).trans p.2⟩⟩

theorem matches_iff (T U : Code S) : read T = read U ↔ agrees T U := by
  rw [read_iff,same_iff]
  constructor
  · rintro ⟨⟨a,b⟩,h⟩
    refine ⟨a,b,?_⟩
    rintro i _ _ ⟨x,hx,rfl,rfl⟩
    exact congrArg (fun t : S => t.val i) (h x hx)
  · rintro ⟨a,b,h⟩
    exact ⟨⟨a,b⟩,fun x hx => Subtype.ext (funext fun i => h i _ _ ⟨x,hx,rfl,rfl⟩)⟩

def Constants (S : Submonoid (Function.End X)) : Prop :=
  ∀ a : X, ∃ c : S, ∀ i, c.val i = a

/-- When all constants belong to S, the two transports can be tested separately. -/
def rigid (T U : Code S) : Prop :=
  support T = support U ∧ kernel T = kernel U ∧
  (∀ a ∈ support T, T.h.val a = U.h.val a) ∧ ∀ i, kernel T (T.g.val i) (U.g.val i)

theorem rigid_iff (T U : Code S) (h : Generated S T) (hc : Constants S) :
    read T = read U ↔ rigid T U := by
  rw [matches_iff]
  constructor
  · rintro ⟨p,q,k⟩
    have e : ∀ a ∈ support T, T.h.val a = U.h.val a := by
      intro a ha
      obtain ⟨c,ec⟩ := hc a
      have hf : Fits T c := by
        refine ⟨fun i => ?_,fun i j _ => (ec i).trans (ec j).symm⟩
        rw [ec]
        exact support_le T ha
      exact k a a a ⟨c,hf,ec _,ec _⟩
    refine ⟨p,q,e,?_⟩
    intro i x hx
    have f := k i _ _ ⟨x,hx,rfl,rfl⟩
    rw [← e _ ⟨x,hx,U.g.val i,rfl⟩] at f
    have d := (valid h x hx).1
    exact (d _).symm.trans ((congrArg T.g.val f).trans (d _))
  · rintro ⟨p,q,e,f⟩
    refine ⟨p,q,?_⟩
    rintro i a b ⟨x,hx,rfl,rfl⟩
    exact (congrArg T.h.val (f i x hx)).trans (e _ ⟨x,hx,_,rfl⟩)

end TransformCode

#print axioms TransformCode.support_le
#print axioms TransformCode.fits_of
#print axioms TransformCode.same_iff
#print axioms TransformCode.read_iff
#print axioms TransformCode.matches_iff
#print axioms TransformCode.rigid_iff
