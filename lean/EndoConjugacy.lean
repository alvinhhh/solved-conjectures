import Init

/-!
Conjugacy on image algebras

The product of a and g acts first by a, then by g. A map on a subalgebra
is represented by a total function whose values off that subalgebra are
irrelevant. All operations, including those of arity zero, are retained.
-/

namespace EndoConjugacy

universe u v

structure Algebra (A : Type u) where
  Symbol : Type v
  arity : Symbol → Nat
  eval : (s : Symbol) → (Fin (arity s) → A) → A

variable {A : Type u}

def product (a g : A → A) : A → A := fun x => g (a x)

def InImage (a : A → A) (y : A) : Prop := ∃ x, a x = y

def Intertwines (a b g : A → A) : Prop := ∀ x, g (a x) = b (g x)

namespace Algebra

variable (T : Algebra.{u,v} A)

def Closed (D : A → Prop) : Prop :=
  ∀ s (p : Fin (T.arity s) → A), (∀ i, D (p i)) → D (T.eval s p)

def Generated (S : A → Prop) (x : A) : Prop :=
  ∀ D, T.Closed D → (∀ y, S y → D y) → D x

def Constant (x : A) : Prop := T.Generated (fun _ => False) x

def SoleConstant (c : A) : Prop :=
  T.Constant c ∧ ∀ x, T.Constant x → x = c

def HomOn (D : A → Prop) (g : A → A) : Prop :=
  ∀ s (p : Fin (T.arity s) → A), (∀ i, D (p i)) →
    g (T.eval s p) = T.eval s (fun i => g (p i))

def Endo (g : A → A) : Prop := T.HomOn (fun _ => True) g

def Independent (S : A → Prop) : Prop :=
  ∀ x, S x → ¬ T.Generated (fun y => S y ∧ y ≠ x) x

def FreeBasis (B : A → Prop) : Prop :=
  (∀ x, T.Generated B x) ∧
  ∀ p : A → A, ∃ g, T.Endo g ∧ ∀ x, B x → g x = p x

/-- Extend an independent subset of a subalgebra to a free generating
set of the whole algebra, with its part in the subalgebra spanning it. -/
def BasisExtension : Prop :=
  ∀ D, T.Closed D → ∀ S : A → Prop, (∀ x, S x → D x) → T.Independent S →
    ∃ B, T.FreeBasis B ∧ (∀ x, S x → B x) ∧
      ∀ x, D x → T.Generated (fun y => B y ∧ D y) x

theorem endoId : T.Endo id := by
  intro s p hp
  rfl

theorem endoProduct {a g : A → A} (ha : T.Endo a) (hg : T.Endo g) :
    T.Endo (product a g) := by
  intro s p hp
  change g (a (T.eval s p)) = T.eval s (fun i => g (a (p i)))
  rw [ha s p hp]
  exact hg s _ (fun _ => True.intro)

theorem imageClosed {a : A → A} (ha : T.Endo a) : T.Closed (InImage a) := by
  intro s p hp
  let q := fun i => Classical.choose (hp i)
  have eq : (fun i => a (q i)) = p := funext fun i => Classical.choose_spec (hp i)
  exact ⟨T.eval s q, (ha s q (fun _ => True.intro)).trans (congrArg (T.eval s) eq)⟩

/-- Equality propagates from generators by closure of the equalizer. -/
theorem agree {D S : A → Prop} {f g : A → A}
    (hd : T.Closed D) (hf : T.HomOn D f) (hg : T.Endo g)
    (hs : ∀ y, S y → D y ∧ f y = g y) {x : A} (hx : T.Generated S x) :
    f x = g x := by
  have hc : T.Closed (fun y => D y ∧ f y = g y) := by
    intro s p hp
    have h := fun i => (hp i).1
    refine ⟨hd s p h, ?_⟩
    rw [hf s p h, hg s p (fun _ => True.intro)]
    exact congrArg (T.eval s) (funext fun i => (hp i).2)
  exact (hx _ hc hs).2

theorem agreeBasis {B : A → Prop} {f g : A → A}
    (hb : T.FreeBasis B) (hf : T.Endo f) (hg : T.Endo g)
    (h : ∀ x, B x → f x = g x) : f = g := by
  funext x
  exact T.agree (D := fun _ => True) (S := B) (fun _ _ _ => True.intro)
    hf hg (fun y hy => ⟨True.intro, h y hy⟩) (hb.1 x)

theorem fixes {g : A → A} (hg : T.Endo g) {x : A} (hx : T.Constant x) :
    g x = x :=
  T.agree (D := fun _ => True) (S := fun _ => False)
    (fun _ _ _ => True.intro) hg T.endoId (fun _ h => False.elim h) hx

theorem basisThrough (ext : T.BasisExtension) {x : A} (hx : ¬ T.Constant x) :
    ∃ B, T.FreeBasis B ∧ B x := by
  have hi : T.Independent (fun y => y = x) := by
    intro y hy h
    subst y
    apply hx
    intro D hd _
    exact h D hd (fun _ q => False.elim (q.2 q.1))
  obtain ⟨B, hb, hs, _⟩ := ext (fun _ => True) (fun _ _ _ => True.intro)
    (fun y => y = x) (fun _ _ => True.intro) hi
  exact ⟨B, hb, hs x rfl⟩

/-- A morphism of the expanded image algebras. -/
def Morphism (a b f : A → A) : Prop :=
  T.HomOn (InImage a) f ∧ (∀ y, InImage a y → InImage b (f y)) ∧
    ∀ y, InImage a y → f (a y) = b (f y)

theorem restrictMap {a b g : A → A} (hg : T.Endo g) (h : Intertwines a b g) :
    T.Morphism a b g := by
  refine ⟨fun s p _ => hg s p (fun _ => True.intro), ?_, fun y _ => h y⟩
  intro y hy
  obtain ⟨x, rfl⟩ := hy
  exact ⟨g x, (h x).symm⟩

/-- Lift a specified morphism, retaining all its values on the image. -/
theorem liftMap (ext : T.BasisExtension) {a b f : A → A}
    (ha : T.Endo a) (hb : T.Endo b) (hf : T.Morphism a b f) :
    ∃ g, T.Endo g ∧ Intertwines a b g ∧ ∀ y, InImage a y → g y = f y := by
  classical
  have hd := T.imageClosed ha
  obtain ⟨B, hB, _, span⟩ := ext (InImage a) hd (fun _ => False)
    (fun _ h => False.elim h) (fun _ h => False.elim h)
  have pre : ∀ x, ∃ v, b v = f (a x) := fun x => hf.2.1 (a x) ⟨x, rfl⟩
  let p := fun x => if InImage a x then f x else Classical.choose (pre x)
  obtain ⟨g, hg, onB⟩ := hB.2 p
  have onImage : ∀ y, InImage a y → g y = f y := by
    intro y hy
    refine (T.agree hd hf.1 hg ?_ (span y hy)).symm
    intro z hz
    exact ⟨hz.2, ((onB z hz.1).trans (ite_eq_left hz.2)).symm⟩
  have eq : product a g = product g b := by
    apply T.agreeBasis hB (T.endoProduct ha hg) (T.endoProduct hg hb)
    intro x hx
    change g (a x) = b (g x)
    rw [onImage (a x) ⟨x, rfl⟩]
    by_cases hi : InImage a x
    · rw [onImage x hi]
      exact hf.2.2 x hi
    · rw [onB x hx]
      unfold p
      rw [ite_eq_right hi]
      exact (Classical.choose_spec (pre x)).symm
  exact ⟨g, hg, fun x => congrFun eq x, onImage⟩

/-- Two-sided absorption in the full endomorphism monoid. -/
def IsZero (z : A → A) : Prop :=
  T.Endo z ∧ ∀ m, T.Endo m → product m z = z ∧ product z m = z

theorem constantZero {c : A} (hc : T.SoleConstant c) :
    T.IsZero (fun _ => c) := by
  constructor
  · intro s p _
    apply Eq.symm
    apply hc.2
    intro D hd h
    exact hd s _ (fun _ => hc.1 D hd h)
  · intro m hm
    exact ⟨rfl, funext fun _ => T.fixes hm hc.1⟩

theorem movePoint (ext : T.BasisExtension) {x : A} (hx : ¬ T.Constant x) (y : A) :
    ∃ m, T.Endo m ∧ m x = y := by
  obtain ⟨B, hb, hbx⟩ := T.basisThrough ext hx
  obtain ⟨m, hm, h⟩ := hb.2 (fun _ => y)
  exact ⟨m, hm, h x hbx⟩

/-- In the presence of any endomorphism distinct from zero, that zero
is the constant map to the unique element generated by the empty set. -/
theorem classifyZero (ext : T.BasisExtension) {z a : A → A}
    (hz : T.IsZero z) (ha : T.Endo a) (hne : a ≠ z) :
    ∃ c, T.SoleConstant c ∧ z = fun _ => c := by
  have diff : ∃ x, a x ≠ z x := by
    apply Classical.byContradiction
    intro h
    exact hne (funext fun x => Classical.byContradiction fun h' => h ⟨x, h'⟩)
  obtain ⟨x, hx⟩ := diff
  have nx : ¬ T.Constant x := fun h => hx ((T.fixes ha h).trans (T.fixes hz.1 h).symm)
  have same : ∀ y, z y = z x := by
    intro y
    obtain ⟨m, hm, he⟩ := T.movePoint ext nx y
    exact (congrArg z he.symm).trans (congrFun (hz.2 m hm).1 x)
  have fixed : T.Constant (z x) := by
    apply Classical.byContradiction
    intro h
    obtain ⟨m, hm, he⟩ := T.movePoint ext h (a x)
    exact hx (he.symm.trans (congrFun (hz.2 m hm).2 x))
  exact ⟨z x, ⟨fixed, fun y hy => (T.fixes hz.1 hy).symm.trans (same y)⟩, funext same⟩

/-- The implication is vacuous for a zero source and when no zero exists. -/
def Protects (a g : A → A) : Prop :=
  ∀ z, T.IsZero z → ∀ m, T.Endo m →
    product m a ≠ z → product (product m a) g ≠ z

def Reflects (a g : A → A) : Prop :=
  ∀ c, T.SoleConstant c → ∀ y, InImage a y → g y = c → y = c

theorem protectsIffReflects (ext : T.BasisExtension) {a g : A → A}
    (ha : T.Endo a) (hg : T.Endo g) : T.Protects a g ↔ T.Reflects a g := by
  constructor
  · intro h c hc y hy he
    obtain ⟨x, rfl⟩ := hy
    apply Classical.byContradiction
    intro ne
    have nx : ¬ T.Constant x := fun k => ne ((T.fixes ha k).trans (hc.2 x k))
    obtain ⟨B, hB, bx⟩ := T.basisThrough ext nx
    obtain ⟨m, hm, assign⟩ := hB.2 (fun _ => x)
    have nz : product m a ≠ (fun _ => c) := by
      intro eq
      exact ne ((congrArg a (assign x bx).symm).trans (congrFun eq x))
    apply h _ (T.constantZero hc) m hm nz
    apply T.agreeBasis hB (T.endoProduct (T.endoProduct hm ha) hg) (T.constantZero hc).1
    intro t ht
    exact (congrArg (fun w => g (a w)) (assign t ht)).trans he
  · intro h z hz m hm nz killed
    obtain ⟨c, hc, eq⟩ := T.classifyZero ext hz (T.endoProduct hm ha) nz
    apply nz
    funext x
    exact (h c hc (a (m x)) ⟨m x, rfl⟩ (congrFun (killed.trans eq) x)).trans (congrFun eq x).symm

def Admissible (a b f : A → A) : Prop := T.Morphism a b f ∧ T.Reflects a f

/-- At zero allow the zero and the identity. -/
def CWitness (a b g : A → A) : Prop :=
  T.Endo g ∧ Intertwines a b g ∧ T.Protects a g ∧
    ∀ z, T.IsZero z → a = z → g = z ∨ g = id

def CConjugate (a b : A → A) : Prop :=
  (∃ g, T.CWitness a b g) ∧ (∃ h, T.CWitness b a h)

theorem cWitnessIff (ext : T.BasisExtension) {a b : A → A}
    (ha : T.Endo a) (hb : T.Endo b) :
    (∃ g, T.CWitness a b g) ↔ ∃ f, T.Admissible a b f := by
  constructor
  · intro witness
    obtain ⟨g, hg, h, hp, _⟩ := witness
    exact ⟨g, T.restrictMap hg h, (T.protectsIffReflects ext ha hg).mp hp⟩
  · intro witness
    obtain ⟨f, hf, hr⟩ := witness
    by_cases hz : T.IsZero a
    · have h : Intertwines a b a := fun x =>
        congrFun ((hz.2 a ha).1.trans (hz.2 b hb).2.symm) x
      refine ⟨a, ha, h, ?_, fun _ _ e => Or.inl e⟩
      intro z hzero m hm ne
      have eq : a = z := (hz.2 z hzero.1).1.symm.trans (hzero.2 a ha).2
      exact False.elim (ne ((hz.2 m hm).1.trans eq))
    · obtain ⟨g, hg, he, agreeOn⟩ := T.liftMap ext ha hb hf
      refine ⟨g, hg, he, (T.protectsIffReflects ext ha hg).mpr ?_, ?_⟩
      · intro c hc y hy gy
        exact hr c hc y hy ((agreeOn y hy).symm.trans gy)
      · intro z hzero eq
        exact False.elim (hz (eq.symm ▸ hzero))

/-- No rank restriction. Each direction may use a different morphism. -/
theorem cConjugateIff (ext : T.BasisExtension) {a b : A → A}
    (ha : T.Endo a) (hb : T.Endo b) :
    T.CConjugate a b ↔ (∃ f, T.Admissible a b f) ∧ (∃ h, T.Admissible b a h) :=
  and_congr (T.cWitnessIff ext ha hb) (T.cWitnessIff ext hb ha)

def LeftConjugate (a b : A → A) : Prop :=
  ∃ g, T.Endo g ∧ Intertwines a b g

def OttoConjugate (a b : A → A) : Prop := T.LeftConjugate a b ∧ T.LeftConjugate b a

theorem leftConjugateIff (ext : T.BasisExtension) {a b : A → A}
    (ha : T.Endo a) (hb : T.Endo b) :
    T.LeftConjugate a b ↔ ∃ f, T.Morphism a b f := by
  constructor
  · intro witness
    obtain ⟨g, hg, h⟩ := witness
    exact ⟨g, T.restrictMap hg h⟩
  · intro witness
    obtain ⟨f, hf⟩ := witness
    obtain ⟨g, hg, h, _⟩ := T.liftMap ext ha hb hf
    exact ⟨g, hg, h⟩

theorem ottoConjugateIff (ext : T.BasisExtension) {a b : A → A}
    (ha : T.Endo a) (hb : T.Endo b) :
    T.OttoConjugate a b ↔ (∃ f, T.Morphism a b f) ∧ (∃ h, T.Morphism b a h) :=
  and_congr (T.leftConjugateIff ext ha hb) (T.leftConjugateIff ext hb ha)

def NaturalConjugate (a b : A → A) : Prop :=
  ∃ g h, T.Endo g ∧ T.Endo h ∧ Intertwines a b g ∧ Intertwines b a h ∧
    product (product a g) h = a ∧ product (product b h) g = b

def ImageIsomorphic (a b : A → A) : Prop :=
  ∃ f k, T.Morphism a b f ∧ T.Morphism b a k ∧
    (∀ y, InImage a y → k (f y) = y) ∧ (∀ y, InImage b y → f (k y) = y)

theorem naturalConjugateIff (ext : T.BasisExtension) {a b : A → A}
    (ha : T.Endo a) (hb : T.Endo b) :
    T.NaturalConjugate a b ↔ T.ImageIsomorphic a b := by
  constructor
  · intro witness
    obtain ⟨g, h, hg, hh, e, d, r, s⟩ := witness
    refine ⟨g, h, T.restrictMap hg e, T.restrictMap hh d, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, rfl⟩ := hy
      exact congrFun r x
    · intro y hy
      obtain ⟨x, rfl⟩ := hy
      exact congrFun s x
  · intro witness
    obtain ⟨f, k, hf, hk, r, s⟩ := witness
    obtain ⟨g, hg, e, gf⟩ := T.liftMap ext ha hb hf
    obtain ⟨h, hh, d, hk'⟩ := T.liftMap ext hb ha hk
    refine ⟨g, h, hg, hh, e, d, ?_, ?_⟩
    · funext x
      have hx : InImage a (a x) := ⟨x, rfl⟩
      exact (congrArg h (gf _ hx)).trans ((hk' _ (hf.2.1 _ hx)).trans (r _ hx))
    · funext x
      have hx : InImage b (b x) := ⟨x, rfl⟩
      exact (congrArg g (hk' _ hx)).trans ((gf _ (hk.2.1 _ hx)).trans (s _ hx))

end Algebra
end EndoConjugacy
