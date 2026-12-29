import DiagramCoordinates
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sets
import Mathlib.Algebra.Group.Equiv.Defs

open InnerMatrix

namespace DiagramInner

/-- Admissible colorings are closed under complement and arbitrary unions. -/
def Closed {X : Type} (G : Graph (X → Prop)) : Prop :=
  (∀ x y, G.rel x y → G.rel (fun i => ¬ x i) (fun i => ¬ y i)) ∧
  (∀ (I : Type) (x y : I → X → Prop), (∀ j, G.rel (x j) (y j)) →
    G.rel (fun i => ∃ j, x j i) (fun i => ∃ j, y j i))

theorem closed_one (X : Type) : Closed (1 : Graph (X → Prop)) := by
  constructor
  · intro x y h
    change x = y at h
    subst y
    rfl
  · intro I x y h
    have e : x = y := funext h
    subst y
    rfl

theorem closed_mul {X : Type} {G H : Graph (X → Prop)}
    (hg : Closed G) (hh : Closed H) : Closed (G * H) := by
  constructor
  · rintro x z ⟨y, hxy, hyz⟩
    exact ⟨fun i => ¬ y i, hg.1 x y hxy, hh.1 y z hyz⟩
  · intro I x z h
    change ∀ j, ∃ y, G.rel (x j) y ∧ H.rel y (z j) at h
    obtain ⟨y, hy⟩ := Classical.axiomOfChoice h
    exact ⟨fun i => ∃ j, y j i, hg.2 I x y (fun j => (hy j).1),
      hh.2 I y z (fun j => (hy j).2)⟩

def flip {X : Type} (G : Graph (X → Prop)) : Graph (X → Prop) :=
  ⟨fun a b => G.rel b a⟩

theorem closed_flip {X : Type} {G : Graph (X → Prop)} (hg : Closed G) :
    Closed (flip G) :=
  ⟨fun x y h => hg.1 y x h, fun I x y h => hg.2 I y x h⟩

variable {X : Type}

/-- Assemble top and bottom colors into a predicate on the diagram. -/
def paint (x y : X → Prop) : Sum X X → Prop := Sum.elim x y

def Admits (G : Graph (X → Prop)) (c : Sum X X → Prop) : Prop :=
  G.rel (fun i => c (.inl i)) (fun i => c (.inr i))

def Respects (R : Setoid (Sum X X)) (c : Sum X X → Prop) : Prop :=
  ∀ p q, R.r p q → (c p ↔ c q)

/-- Two points agree in every admissible coloring. -/
def partitionOf (G : Graph (X → Prop)) : Setoid (Sum X X) where
  r p q := ∀ c, Admits G c → (c p ↔ c q)
  iseqv := {
    refl := fun _ _ _ => Iff.rfl
    symm := fun h c hc => (h c hc).symm
    trans := fun h k c hc => (h c hc).trans (k c hc)
  }

/-- Every block of the diagram must be monochromatic. -/
def graphOf (R : Setoid (Sum X X)) : Graph (X → Prop) :=
  ⟨fun x y => Respects R (paint x y)⟩

theorem closed_graphOf (R : Setoid (Sum X X)) : Closed (graphOf R) := by
  constructor
  · intro x y h p q hpq
    have e := not_congr (h p q hpq)
    cases p <;> cases q <;> exact e
  · intro I x y h p q hpq
    have e : (∃ j, paint (x j) (y j) p) ↔ (∃ j, paint (x j) (y j) q) := by
      constructor
      · rintro ⟨j, hj⟩
        exact ⟨j, (h j p q hpq).mp hj⟩
      · rintro ⟨j, hj⟩
        exact ⟨j, (h j p q hpq).mpr hj⟩
    cases p <;> cases q <;> exact e

theorem admits_graphOf (R : Setoid (Sum X X)) (c : Sum X X → Prop) :
    Admits (graphOf R) c ↔ Respects R c := by
  have e : paint (fun i => c (.inl i)) (fun i => c (.inr i)) = c := by
    funext p
    cases p <;> rfl
  change Respects R (paint (fun i => c (.inl i)) (fun i => c (.inr i))) ↔ Respects R c
  rw [e]

private theorem setoid_eq {R S : Setoid (Sum X X)} (e : R.r = S.r) : R = S := by
  cases R with
  | mk r hr =>
    cases S with
    | mk s hs =>
      change r = s at e
      subst s
      rfl

theorem partitionOf_graphOf (R : Setoid (Sum X X)) :
    partitionOf (graphOf R) = R := by
  have e : (partitionOf (graphOf R)).r = R.r := by
    funext p q
    apply propext
    constructor
    · intro h
      have hc : Respects R (R.r p) := by
        intro a b hab
        exact ⟨fun ha => R.iseqv.trans ha hab, fun hb => R.iseqv.trans hb (R.iseqv.symm hab)⟩
      exact (h (R.r p) ((admits_graphOf R _).mpr hc)).mp (R.iseqv.refl p)
    · intro hpq c hc
      exact (admits_graphOf R c).mp hc p q hpq
  exact setoid_eq e

variable {G : Graph (X → Prop)}

private theorem admits_union (hg : Closed G) {I : Type} (f : I → Sum X X → Prop)
    (h : ∀ i, Admits G (f i)) : Admits G (fun p => ∃ i, f i p) :=
  hg.2 I (fun j i => f j (.inl i)) (fun j i => f j (.inr i)) h

/-- The block of p is the complement of the union of all colors missing p. -/
theorem admits_block (hg : Closed G) (p : Sum X X) :
    Admits G ((partitionOf G).r p) := by
  let I := {c : Sum X X → Prop // Admits G c ∧ ¬ c p}
  have hu := admits_union hg (fun i : I => i.val) (fun i => i.property.1)
  have hn : Admits G (fun q => ¬ ∃ i : I, i.val q) := hg.1 _ _ hu
  have e : (fun q => ¬ ∃ i : I, i.val q) = (partitionOf G).r p := by
    funext q
    apply propext
    constructor
    · intro h c hc
      constructor
      · intro hp
        apply Classical.byContradiction
        intro hq
        have hnc : Admits G (fun r => ¬ c r) := hg.1 _ _ hc
        exact h ⟨⟨fun r => ¬ c r, hnc, fun k => k hp⟩, hq⟩
      · intro hq
        apply Classical.byContradiction
        intro hp
        exact h ⟨⟨c, hc, hp⟩, hq⟩
    · rintro h ⟨i, hi⟩
      exact i.property.2 ((h i.val i.property.1).mpr hi)
  exact Eq.mp (congrArg (Admits G) e) hn

/-- A block-constant coloring is the union of the blocks of its colored points. -/
theorem admits_of_respects (hg : Closed G) (c : Sum X X → Prop)
    (hc : Respects (partitionOf G) c) : Admits G c := by
  let I := {p : Sum X X // c p}
  have hu := admits_union hg (fun i : I => (partitionOf G).r i.val)
    (fun i => admits_block hg i.val)
  have e : (fun q => ∃ i : I, (partitionOf G).r i.val q) = c := by
    funext q
    apply propext
    constructor
    · rintro ⟨i, hi⟩
      exact (hc i.val q hi).mp i.property
    · intro hq
      exact ⟨⟨q, hq⟩, (partitionOf G).iseqv.refl q⟩
  exact Eq.mp (congrArg (Admits G) e) hu

theorem graphOf_partitionOf (hg : Closed G) : graphOf (partitionOf G) = G := by
  apply Graph.ext
  funext x y
  apply propext
  constructor
  · intro h
    exact admits_of_respects hg (paint x y) h
  · intro h p q hpq
    exact hpq (paint x y) h

def coloringEquiv (X : Type) : {G : Graph (X → Prop) // Closed G} ≃ Setoid (Sum X X) where
  toFun G := partitionOf G.val
  invFun R := ⟨graphOf R, closed_graphOf R⟩
  left_inv G := Subtype.ext (graphOf_partitionOf G.property)
  right_inv := partitionOf_graphOf

theorem difunctional (hg : Closed G) : G * flip G * G = G := by
  apply Graph.ext
  funext x z
  apply propext
  constructor
  · rintro ⟨w, ⟨y, hxy, hwy⟩, hwz⟩
    have h : (graphOf (partitionOf G)).rel x z := by
      intro p q hpq
      have a := hpq (paint x y) hxy
      have b := hpq (paint w y) hwy
      have c := hpq (paint w z) hwz
      cases p <;> cases q
      · exact a
      · exact a.trans (b.symm.trans c)
      · exact c.trans (b.symm.trans a)
      · exact c
    rw [graphOf_partitionOf hg] at h
    exact h
  · intro h
    exact ⟨x, ⟨z, h, h⟩, h⟩

end DiagramInner


/-!
# Stacking two-row partitions

Every coloring of a partition is constant on its blocks.
Multiplication identifies the middle colors. The resulting partition is
the restriction to the outside rows of the least equivalence relation
containing the two given diagrams on the three rows.
-/

namespace DiagramInner
open InnerMatrix

def shapes (X : Type) : Submonoid (Graph (X → Prop)) where
  carrier := {G | Closed G}
  one_mem' := closed_one X
  mul_mem' := closed_mul

abbrev Partition (X : Type) := ↥(shapes X)

variable {X : Type}

def toPartition (X : Type) : Partition X ≃ Setoid (Sum X X) := coloringEquiv X

instance finiteShapes [Finite X] : Finite (Partition X) := by
  classical
  let := Fintype.ofFinite X
  refine Finite.of_injective (fun G : Partition X => G.val.rel) ?_
  exact fun _ _ h => Subtype.ext (Graph.ext h)

instance diagramReflect : Reflect (Partition X) where
  rev A := ⟨flip A.val, closed_flip A.property⟩
  twice _ := Subtype.ext (Graph.ext rfl)
  turn A B := by
    apply Subtype.ext
    apply Graph.ext
    funext x y
    apply propext
    change (∃ z, A.val.rel y z ∧ B.val.rel z x) ↔ ∃ z, B.val.rel z x ∧ A.val.rel y z
    exact ⟨fun ⟨z,h,k⟩ => ⟨z,k,h⟩,fun ⟨z,h,k⟩ => ⟨z,k,h⟩⟩
  regular A := Subtype.ext (difunctional A.property)

theorem reflect_partition (A : Partition X) (p q : Sum X X) :
    (toPartition X (rev A)).r p q ↔ (toPartition X A).r p.swap q.swap := by
  change (∀ c, Admits (flip A.val) c → (c p ↔ c q)) ↔
    ∀ c, Admits A.val c → (c p.swap ↔ c q.swap)
  constructor
  · intro h c hc
    exact h (fun i => c i.swap) hc
  · intro h c hc
    have t := h (fun i => c i.swap) hc
    cases p <;> cases q <;> exact t

abbrev Strip (X : Type) := Sum X (Sum X X)

def above : Sum X X → Strip X := Sum.elim Sum.inl (fun x => .inr (.inl x))

def below : Sum X X → Strip X := Sum.inr

def outside : Sum X X → Strip X := Sum.elim Sum.inl (fun x => .inr (.inr x))

def contains (T : Setoid (Strip X)) (f : Sum X X → Strip X)
    (R : Setoid (Sum X X)) : Prop :=
  ∀ i j, R.r i j → T.r (f i) (f j)

def Connected (R S : Setoid (Sum X X)) (p q : Sum X X) : Prop :=
  ∀ T : Setoid (Strip X), contains T above R → contains T below S →
    T.r (outside p) (outside q)

private def monoColor (c : Strip X → Prop) : Setoid (Strip X) :=
  ⟨fun p q => c p ↔ c q,fun _ => Iff.rfl,fun h => h.symm,fun h k => h.trans k⟩

private def stripColor (c : Sum X X → Prop) (y : X → Prop) : Strip X → Prop :=
  Sum.elim (fun i => c (.inl i)) (Sum.elim y (fun i => c (.inr i)))

theorem stacked (A B : Partition X) (p q : Sum X X) :
    (toPartition X (A * B)).r p q ↔ Connected (toPartition X A) (toPartition X B) p q := by
  change (∀ c, Admits (A.val * B.val) c → (c p ↔ c q)) ↔
    Connected (partitionOf A.val) (partitionOf B.val) p q
  constructor
  · intro h T ha hb
    let c : Sum X X → Prop := fun i => T.r (outside p) (outside i)
    let y : X → Prop := fun i => T.r (outside p) (.inr (.inl i))
    have tr (i j : Strip X) (he : T.r i j) :
        T.r (outside p) i ↔ T.r (outside p) j :=
      ⟨fun t => T.iseqv.trans t he,fun t => T.iseqv.trans t (T.iseqv.symm he)⟩
    have left : A.val.rel (fun i => c (.inl i)) y := by
      rw [← graphOf_partitionOf A.property]
      intro i j hij
      have e := tr _ _ (ha i j hij)
      cases i <;> cases j <;> exact e
    have right : B.val.rel y (fun i => c (.inr i)) := by
      rw [← graphOf_partitionOf B.property]
      intro i j hij
      have e := tr _ _ (hb i j hij)
      cases i <;> cases j <;> exact e
    exact (h c ⟨y,left,right⟩).mp (T.iseqv.refl _)
  · rintro h c ⟨y,ha,hb⟩
    let T := monoColor (stripColor c y)
    have u : contains T above (partitionOf A.val) := by
      intro i j hij
      have e := hij (paint (fun z => c (.inl z)) y) ha
      cases i <;> cases j <;> exact e
    have v : contains T below (partitionOf B.val) := by
      intro i j hij
      have e := hij (paint y (fun z => c (.inr z))) hb
      cases i <;> cases j <;> exact e
    have e := h T u v
    cases p <;> cases q <;> exact e

/-- Reflection in the horizontal axis suffices for any submonoid. -/
@[instance_reducible] def restrict {S : Type} [Monoid S] [Reflect S] (A : Submonoid S)
    (h : ∀ x ∈ A, rev x ∈ A) : Reflect ↥A where
  rev a := ⟨rev a.val,h a.val a.property⟩
  twice a := Subtype.ext (twice a.val)
  turn a b := Subtype.ext (turn a.val b.val)
  regular a := Subtype.ext (regular a.val)

end DiagramInner


namespace DiagramInner
open InnerMatrix

namespace Cover

variable {M S : Type} [Monoid M] [Monoid S] [Reflect S] (C : Cover M S)

/-- Generate pairs of right ideals with their two left multipliers. -/
inductive Built : Panel S → Prop
  | unit : Built .full
  | gen (g h : M) : Built (C.atom g h)
  | mul {A B : Panel S} : Built A → Built B → Built (A.next B)

def decode (A : Panel S) : Graph M := C.lift A.graph

theorem decode_full : C.decode .full = 1 := by rw [decode, Panel.graph_full, lift_one]

theorem decode_next (A B : Panel S) :
    C.decode (A.next B) = C.decode A * C.decode B := by
  exact (congrArg C.lift (A.graph_next B)).trans (C.lift_mul A.graph B.graph)

theorem decode_eq (A B : Panel S) : C.decode A = C.decode B ↔ A.same B :=
  (C.lift_injective.eq_iff).trans (Panel.kernel A B)

theorem membership (R : Graph M) : R ∈ Inn M ↔ ∃ A, C.Built A ∧ C.decode A = R := by
  constructor
  · intro hR
    induction hR using Submonoid.closure_induction with
    | mem _ h =>
      obtain ⟨g,h,rfl⟩ := h
      exact ⟨_,.gen g h,C.lift_atom g h⟩
    | one => exact ⟨_,.unit,C.decode_full⟩
    | mul _ _ _ _ i j =>
      obtain ⟨A,ha,rfl⟩ := i
      obtain ⟨B,hb,rfl⟩ := j
      exact ⟨_,ha.mul hb,C.decode_next A B⟩
  · rintro ⟨A,ha,rfl⟩
    induction ha with
    | unit =>
      rw [decode_full]
      exact (Inn M).one_mem
    | gen g h =>
      rw [decode,lift_atom]
      apply Submonoid.subset_closure
      exact ⟨g,h,rfl⟩
    | mul _ _ i j =>
      rw [decode_next]
      exact (Inn M).mul_mem i j

abbrev Pair := {A : Panel S // C.Built A}

def coincidence : Setoid C.Pair where
  r A B := A.val.same B.val
  iseqv := {
    refl := fun a => (C.decode_eq a.val a.val).mp rfl
    symm := fun {a b} h => (C.decode_eq b.val a.val).mp ((C.decode_eq a.val b.val).mpr h).symm
    trans := fun {a b c} h k => (C.decode_eq a.val c.val).mp
      (((C.decode_eq a.val b.val).mpr h).trans ((C.decode_eq b.val c.val).mpr k)) }

abbrev Model := Quotient C.coincidence

def tag (A : C.Pair) : C.Model := Quotient.mk C.coincidence A

def read : C.Model → Graph M :=
  Quotient.lift (fun A : C.Pair => C.decode A.val)
    (fun a b h => (C.decode_eq a.val b.val).mpr h)

theorem read_tag (A : C.Pair) : C.read (C.tag A) = C.decode A.val := rfl

theorem read_injective : Function.Injective C.read := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro a b e
  exact Quotient.sound ((C.decode_eq a.val b.val).mp e)

def point : C.Model := C.tag ⟨_,.unit⟩

def times (x y : C.Model) : C.Model :=
  Quotient.liftOn₂ x y
    (fun A B : C.Pair => C.tag ⟨A.val.next B.val,A.property.mul B.property⟩)
    (by
      intro a b c d h k
      apply C.read_injective
      change C.decode (a.val.next b.val) = C.decode (c.val.next d.val)
      rw [decode_next,decode_next,(C.decode_eq _ _).mpr h,(C.decode_eq _ _).mpr k])

theorem read_times (x y : C.Model) : C.read (C.times x y) = C.read x * C.read y := by
  refine Quotient.inductionOn₂ x y ?_
  exact fun a b => C.decode_next a.val b.val

theorem read_point : C.read C.point = 1 := C.decode_full

instance modelMonoid : Monoid C.Model where
  one := C.point
  mul := C.times
  one_mul := fun x => C.read_injective (by
    change C.read (C.times C.point x) = C.read x
    rw [read_times,read_point,one_mul])
  mul_one := fun x => C.read_injective (by
    change C.read (C.times x C.point) = C.read x
    rw [read_times,read_point,mul_one])
  mul_assoc := fun x y z => C.read_injective (by
    change C.read (C.times (C.times x y) z) = C.read (C.times x (C.times y z))
    simp only [read_times, mul_assoc])

theorem read_mem (x : C.Model) : C.read x ∈ Inn M := by
  refine Quotient.inductionOn x ?_
  intro a
  exact (C.membership _).mpr ⟨a.val,a.property,rfl⟩

noncomputable def classify : C.Model ≃* ↥(Inn M) where
  toEquiv := Equiv.ofBijective (fun x => ⟨C.read x,C.read_mem x⟩) (by
    constructor
    · intro x y h
      exact C.read_injective (congrArg Subtype.val h)
    · rintro ⟨R,hR⟩
      obtain ⟨A,ha,rfl⟩ := (C.membership R).mp hR
      exact ⟨C.tag ⟨A,ha⟩,rfl⟩)
  map_mul' x y := Subtype.ext (C.read_times x y)

theorem classify_tag (A : Panel S) (ha : C.Built A) (x y : M) :
    (C.classify (C.tag ⟨A,ha⟩)).val.rel x y ↔
    (A.allowed (C.shape x) ∧ A.value (C.shape x) = C.shape y) ∧
      C.depth x = C.depth y := Iff.rfl

theorem finite_model [Finite S] : Finite C.Model := by
  classical
  let := Fintype.ofFinite S
  have hf : Finite (Graph S) :=
    Finite.of_injective (fun x : Graph S => x.rel) fun _ _ h => Graph.ext h
  have hsub (x : C.Model) : ∃ G : Graph S, C.lift G = C.read x := by
    obtain ⟨A,_,he⟩ := (C.membership _).mp (C.read_mem x)
    exact ⟨A.graph,he⟩
  refine Finite.of_injective (fun x => Classical.choose (hsub x)) ?_
  intro x y h
  apply C.read_injective
  rw [← Classical.choose_spec (hsub x),← Classical.choose_spec (hsub y)]
  exact congrArg C.lift h

include C in
theorem finite_inner [Finite S] : Finite ↥(Inn M) :=
  let := C.finite_model
  Finite.of_surjective C.classify C.classify.surjective

end Cover

noncomputable def partitionModel (X : Type) :
    (Cover.plain (Partition X)).Model ≃* ↥(Inn (Partition X)) :=
  (Cover.plain (Partition X)).classify

end DiagramInner
