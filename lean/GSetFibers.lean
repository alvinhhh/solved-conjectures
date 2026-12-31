import Init

/-!
Natural conjugacy on a group action

The invariant is an isomorphism of the two image systems preserving the
families of subsets of group elements fixing a point of each fibre.
The only action laws needed are identity, composition and two-sided undo.
-/

namespace GSetFibers

universe u v

structure Action (G : Type u) (X : Type v) where
  act : G → X → X
  one : G
  mul : G → G → G
  inv : G → G
  unit : ∀ x, act one x = x
  comp : ∀ g h x, act (mul g h) x = act g (act h x)
  undo : ∀ g x, act (inv g) (act g x) = x
  redo : ∀ g x, act g (act (inv g) x) = x

variable {G : Type u} {X : Type v} (A : Action G X)

def Equivariant (a : X → X) : Prop :=
  ∀ k x, a (A.act k x) = A.act k (a x)

def Inter (a b u : X → X) : Prop :=
  ∀ x, u (a x) = b (u x)

def Natural (a b : X → X) : Prop :=
  ∃ u v : X → X, Equivariant A u ∧ Equivariant A v ∧
    Inter a b u ∧ Inter b a v ∧
    (∀ x, v (b (u x)) = a x) ∧ (∀ x, u (a (v x)) = b x)

def Orbit (x y : X) : Prop := ∃ k, A.act k x = y

private theorem orbitEq (k : G) (x : X) : Orbit A (A.act k x) = Orbit A x := by
  funext y
  apply propext
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨A.mul l k, A.comp l k x⟩
  · rintro ⟨l, rfl⟩
    exact ⟨A.mul l (A.inv k), by rw [A.comp, A.undo]⟩

private theorem chooseEq {P Q : X → Prop} (p : ∃ x, P x) (q : ∃ x, Q x)
    (h : P = Q) : Classical.choose p = Classical.choose q := by
  cases h
  rfl

private theorem transport {x y : X}
    (h : ∀ k, A.act k x = x → A.act k y = y)
    {k l : G} (w : A.act k x = A.act l x) : A.act k y = A.act l y := by
  have t := h (A.mul (A.inv l) k) (by rw [A.comp, w, A.undo])
  rw [A.comp] at t
  have e := congrArg (A.act l) t
  rw [A.redo] at e
  exact e

/-- An invariant relation has an equivariant selection when each point
admits a value fixed by its stabilizer. -/
theorem select (P : X → X → Prop)
    (move : ∀ k x y, P x y → P (A.act k x) (A.act k y))
    (localChoice : ∀ x, ∃ y, P x y ∧ ∀ k, A.act k x = x → A.act k y = y) :
    ∃ f : X → X, Equivariant A f ∧ ∀ x, P x (f x) := by
  have existsRep : ∀ x, ∃ y, Orbit A x y := fun x => ⟨x, A.one, A.unit x⟩
  let r := fun x => Classical.choose (existsRep x)
  have same : ∀ k x, r (A.act k x) = r x := fun k x =>
    chooseEq (existsRep (A.act k x)) (existsRep x) (orbitEq A k x)
  have fromRep : ∀ x, ∃ k, A.act k (r x) = x := by
    intro x
    obtain ⟨k, hk⟩ := Classical.choose_spec (existsRep x)
    change A.act k x = r x at hk
    exact ⟨A.inv k, by rw [← hk, A.undo]⟩
  let j := fun x => Classical.choose (fromRep x)
  have back : ∀ x, A.act (j x) (r x) = x := fun x =>
    Classical.choose_spec (fromRep x)
  let y := fun x => Classical.choose (localChoice x)
  have hy : ∀ x, P x (y x) ∧ ∀ k, A.act k x = x → A.act k (y x) = y x :=
    fun x => Classical.choose_spec (localChoice x)
  refine ⟨fun x => A.act (j x) (y (r x)), ?_, ?_⟩
  · intro k x
    change A.act (j (A.act k x)) (y (r (A.act k x))) = A.act k (A.act (j x) (y (r x)))
    rw [same, ← A.comp]
    apply transport A (hy (r x)).2
    have h := back (A.act k x)
    rw [same] at h
    rw [A.comp, back]
    exact h
  · intro x
    have h := move (j x) (r x) (y (r x)) (hy (r x)).1
    rw [back] at h
    exact h

abbrev Image (a : X → X) := {y : X // ∃ z, a z = y}

def node (a : X → X) (x : X) : Image a := ⟨a x, x, rfl⟩

def Label (a : X → X) (y : X) (H : G → Prop) : Prop :=
  ∃ z, a z = y ∧ ∀ k, H k → A.act k z = z

/-- Conditions on a map of images only. The arguments x name image
points via a, so duplicate names impose the same value. -/
structure Compatible (a b : X → X) (f : Image a → Image b) : Prop where
  equiv : ∀ k x, (f (node a (A.act k x))).val = A.act k (f (node a x)).val
  commute : ∀ x, (f (node a (a x))).val = b (f (node a x)).val
  labels : ∀ x H, Label A a (a x) H → Label A b (f (node a x)).val H

def Isomorphic (a b : X → X) : Prop :=
  ∃ f : Image a → Image b, ∃ g : Image b → Image a,
    Compatible A a b f ∧ Compatible A b a g ∧
    (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y)

variable {a b : X → X}

private def restrictMap {u : X → X} (hu : Inter a b u) (y : Image a) : Image b :=
  ⟨u y.val, by
    obtain ⟨x, hx⟩ := y.property
    exact ⟨u x, by rw [← hx, hu x]⟩⟩

private theorem restrictCompatible {u : X → X} (ha : Equivariant A a)
    (eu : Equivariant A u) (hu : Inter a b u) :
    Compatible A a b (restrictMap hu) := by
  constructor
  · intro k x
    change u (a (A.act k x)) = A.act k (u (a x))
    rw [ha k x, eu k (a x)]
  · intro x
    exact hu (a x)
  · intro x H lab
    obtain ⟨z, hz, hfix⟩ := lab
    refine ⟨u z, ?_, ?_⟩
    · change b (u z) = u (a x)
      rw [← hu z, hz]
    · intro k hk
      rw [← eu k z, hfix k hk]

/-- The fibre labels are sufficient for simultaneous extension on all
orbits. The intertwiner agrees with f at every image point. -/
theorem lift (ha : Equivariant A a) (hb : Equivariant A b)
    {f : Image a → Image b} (hf : Compatible A a b f) :
    ∃ u : X → X, Equivariant A u ∧ Inter a b u ∧
      ∀ x, u (a x) = (f (node a x)).val := by
  let P : X → X → Prop := fun x y =>
    b y = (f (node a x)).val ∧ ∀ z, a z = x → y = (f (node a z)).val
  have move : ∀ k x y, P x y → P (A.act k x) (A.act k y) := by
    intro k x y hp
    constructor
    · rw [hb k y, hp.1, hf.equiv k x]
    · intro z hz
      have h : a (A.act (A.inv k) z) = x := by rw [ha (A.inv k) z, hz, A.undo]
      rw [hp.2 _ h, ← hf.equiv k (A.act (A.inv k) z), A.redo]
  have loc : ∀ x, ∃ y, P x y ∧ ∀ k, A.act k x = x → A.act k y = y := by
    intro x
    by_cases h : ∃ z, a z = x
    · obtain ⟨z, rfl⟩ := h
      refine ⟨(f (node a z)).val, ⟨(hf.commute z).symm, ?_⟩, ?_⟩
      · intro w hw
        have e : node a z = node a w := Subtype.ext hw.symm
        rw [e]
      · intro k hk
        have e : node a (A.act k z) = node a z :=
          Subtype.ext ((ha k z).trans hk)
        rw [← hf.equiv k z, e]
    · obtain ⟨y, hy, fix⟩ := hf.labels x (fun k => A.act k x = x)
        ⟨x, rfl, fun _ hk => hk⟩
      exact ⟨y, ⟨hy, fun z hz => False.elim (h ⟨z, hz⟩)⟩, fix⟩
  obtain ⟨u, eu, up⟩ := select A P move loc
  have agree : ∀ x, u (a x) = (f (node a x)).val := fun x => (up (a x)).2 x rfl
  exact ⟨u, eu, fun x => (agree x).trans (up x).1.symm, agree⟩

/-- The two decorated image systems classify natural conjugacy for any
group action. No commutativity or finiteness assumption is made. -/
theorem classify (ha : Equivariant A a) (hb : Equivariant A b) :
    Natural A a b ↔ Isomorphic A a b := by
  constructor
  · rintro ⟨u, v, eu, ev, hu, hv, uv, vu⟩
    refine ⟨restrictMap hu, restrictMap hv, restrictCompatible A ha eu hu,
      restrictCompatible A hb ev hv, ?_, ?_⟩
    · intro y
      apply Subtype.ext
      change v (u y.val) = y.val
      obtain ⟨z, hz⟩ := y.property
      rw [← hz, hu z, uv z]
    · intro y
      apply Subtype.ext
      change u (v y.val) = y.val
      obtain ⟨z, hz⟩ := y.property
      rw [← hz, hv z, vu z]
  · rintro ⟨f, g, hf, hg, gf, fg⟩
    obtain ⟨u, eu, hu, uf⟩ := lift A ha hb hf
    obtain ⟨v, ev, hv, vg⟩ := lift A hb ha hg
    refine ⟨u, v, eu, ev, hu, hv, ?_, ?_⟩
    · intro x
      have e : node b (u x) = f (node a x) := Subtype.ext ((hu x).symm.trans (uf x))
      rw [vg (u x), e, gf]
      rfl
    · intro x
      have e : node a (v x) = g (node b x) := Subtype.ext ((hv x).symm.trans (vg x))
      rw [uf (v x), e, fg]
      rfl

end GSetFibers
