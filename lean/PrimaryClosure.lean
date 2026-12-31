import Init

/-!
# Product reversal on a transformation monoid

Functions act on the right. A permutation group is represented by its
membership predicate on self-maps, with the group laws stated pointwise.
The generated monoid is the inductive closure under multiplication.
-/

namespace PrimaryTrans

abbrev Family (X : Type) := (X → X) → Prop

variable {X : Type}

def mul (f g : X → X) : X → X := fun x => g (f x)

infixl:70 " ⋆ₚ " => PrimaryTrans.mul

def Mutual (f g : X → X) : Prop :=
  (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x)

structure GroupOn (G : Family X) : Prop where
  one : G id
  comp : ∀ {f g}, G f → G g → G (f ⋆ₚ g)
  inv : ∀ {f}, G f → ∃ g, G g ∧ Mutual f g

def Trivial (G : Family X) : Prop := ∀ f, G f → f = id

def Full (G : Family X) : Prop :=
  ∀ f g, Mutual f g → G f

inductive Word (G : Family X) (t : X → X) : (X → X) → Prop
  | perm {g} : G g → Word G t g
  | letter : Word G t t
  | append {f g} : Word G t f → Word G t g → Word G t (f ⋆ₚ g)

def Edge (G : Family X) (t x y : X → X) : Prop :=
  ∃ u v, Word G t u ∧ Word G t v ∧ u ⋆ₚ v = x ∧ v ⋆ₚ u = y

/-- Every endpoint of an edge already belongs to the generated monoid. -/
def Good (G : Family X) : Prop :=
  ∀ t x y z, Edge G t x y → Edge G t y z → Edge G t x z

def Collapses (f : X → X) : Prop := ∀ a b, f a = f b

def Inj (f : X → X) : Prop := ∀ ⦃a b⦄, f a = f b → a = b

variable {G : Family X} {t f g x y z : X → X}

theorem GroupOn.inj (h : GroupOn G) (hf : G f) : Inj f := by
  obtain ⟨u, _, hu, _⟩ := h.inv hf
  intro a b e
  exact (hu a).symm.trans ((congrArg u e).trans (hu b))

theorem Word.unit_or (h : GroupOn G) (ht : ¬ Inj t) (w : Word G t f) :
    G f ∨ ¬ Inj f := by
  induction w with
  | perm hp => exact .inl hp
  | letter => exact .inr ht
  | @append a b _ _ ha hb =>
    apply Classical.or_iff_not_imp_left.mpr
    intro no hi
    have ga : G a := ha.resolve_right fun fail =>
      fail (fun {_ _} e => hi (congrArg b e))
    obtain ⟨u, _, _, hu⟩ := h.inv ga
    have gb : G b := hb.resolve_right fun fail => by
      apply fail
      intro p q e
      have eq : u p = u q := hi (by change b (a (u p)) = b (a (u q)); rw [hu, hu, e])
      exact (hu p).symm.trans ((congrArg a eq).trans (hu q))
    exact no (h.comp ga gb)

theorem Edge.flip (h : Edge G t x y) : Edge G t y x := by
  obtain ⟨u,v,a,b,c,d⟩ := h
  exact ⟨v,u,b,a,d,c⟩

theorem Edge.member (h : Edge G t x y) : Word G t x := by
  obtain ⟨u,v,a,b,rfl,_⟩ := h
  exact a.append b

theorem Edge.square (h : Edge G t x y) (cy : Collapses y) :
    Collapses (x ⋆ₚ x) := by
  obtain ⟨u,v,_,_,rfl,rfl⟩ := h
  exact fun a b => congrArg v (cy (u a) (u b))

theorem commute_word (ht : Trivial G) (wf : Word G t f) (wg : Word G t g) :
    f ⋆ₚ g = g ⋆ₚ f := by
  have step : ∀ k, Word G t k → t ⋆ₚ k = k ⋆ₚ t := by
    intro k wk
    induction wk with
    | perm hp => rw [ht _ hp]; rfl
    | letter => rfl
    | @append a b _ _ ca cb =>
      funext p
      exact (congrArg b (congrFun ca p)).trans (congrFun cb (a p))
  induction wf with
  | perm hp => rw [ht _ hp]; rfl
  | letter => exact step g wg
  | @append a b _ _ ca cb =>
    funext p
    exact (congrFun cb (a p)).trans (congrArg b (congrFun ca p))

theorem trivial_good (ht : Trivial G) : Good G := by
  intro t x y z xy yz
  obtain ⟨u,v,wu,wv,rfl,rfl⟩ := yz
  rw [← commute_word ht wu wv]
  exact xy

end PrimaryTrans
