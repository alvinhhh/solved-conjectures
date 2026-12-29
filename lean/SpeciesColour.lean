import DiagramModel
import SpeciesRelabel

/-!
# Colourings and simultaneous conjugation

DiagramInner models the ordinary partition monoid by its two-row colourings.
We use the same equivalence relations, with the two copies indexed by Bool.
-/

namespace NormalDiagram

open DiagramInner InnerMatrix Equiv

abbrev Palette (X : Type) := X → Prop

variable {X : Type}

def point : X × Bool → Sum X X
  | (i,false) => .inl i
  | (i,true) => .inr i

def ends : Sum X X → X × Bool
  | .inl i => (i,false)
  | .inr i => (i,true)

@[instance_reducible] def rows (P : Partition X) : Diagram X :=
  Setoid.comap point (toPartition X P)

def partEquiv (X : Type) : Partition X ≃ Diagram X where
  toFun := rows
  invFun D := (toPartition X).symm (Setoid.comap ends D)
  left_inv P := by
    apply (toPartition X).injective
    rw [Equiv.apply_symm_apply]
    apply Setoid.ext
    rintro (i|i) (j|j) <;> rfl
  right_inv D := by
    rw [rows,Equiv.apply_symm_apply]
    apply Setoid.ext
    rintro ⟨i,c⟩ ⟨j,d⟩
    cases c <;> cases d <;> rfl

def side (c : Bool) (u v : Palette X) : Palette X := if c then v else u

abbrev Fits (P : Partition X) (u v : Palette X) : Prop := P.val.rel u v

variable {P Q : Partition X} {u v w t : Palette X}

theorem fits_mul : Fits (P * Q) u w ↔ ∃ v, Fits P u v ∧ Fits Q v w := Iff.rfl

theorem fits_ext (h : ∀ x y, Fits P x y ↔ Fits Q x y) : P = Q :=
  Subtype.ext (Graph.ext (funext fun x => funext fun y => propext (h x y)))

theorem eq_bits {i j : X} {c d : Bool} :
    (rows P).r (i,c) (j,d) ↔ ∀ x y, Fits P x y → (side c x y i ↔ side d x y j) := by
  constructor
  · intro h x y hxy
    have hh := h (paint x y) hxy
    cases c <;> cases d <;> exact hh
  · intro h z hz
    have hh := h (fun a => z (.inl a)) (fun a => z (.inr a)) hz
    cases c <;> cases d <;> exact hh

theorem fits_of_bits
    (h : ∀ i j c d, (rows P).r (i,c) (j,d) → (side c u v i ↔ side d u v j)) :
    Fits P u v := by
  apply admits_of_respects P.property (paint u v)
  rintro (i|i) (j|j) k
  · exact h i j false false k
  · exact h i j false true k
  · exact h i j true false k
  · exact h i j true true k

def blank : Palette X := fun _ => False

theorem fits_blank (P : Partition X) : Fits P blank blank := by
  apply fits_of_bits
  intro i j c d _
  cases c <;> cases d <;> exact Iff.rfl

/-- Rectangularity of a partition relation. -/
theorem rectangle (huv : Fits P u v) (htv : Fits P t v) (htw : Fits P t w) : Fits P u w := by
  have h : (P.val * flip P.val * P.val).rel u w := ⟨t,⟨v,huv,htv⟩,htw⟩
  rw [difunctional P.property] at h
  exact h

/-- A unit transported to a partition. -/
def wire (e : Perm X) : Partition X where
  val := ⟨fun x y => ∀ i, x i ↔ y (e i)⟩
  property := by
    constructor
    · intro x y k i
      exact not_congr (k i)
    · intro I x y k i
      exact exists_congr fun j => k j i

theorem wire_id (e : Perm X) : wire e * wire e.symm = 1 := by
  apply fits_ext
  intro x z
  change (∃ y : Palette X, (∀ i, x i ↔ y (e i)) ∧ (∀ i, y i ↔ z (e.symm i))) ↔ x = z
  constructor
  · rintro ⟨y,h,k⟩
    exact funext fun i => propext ((h i).trans (by simpa using k (e i)))
  · rintro rfl
    refine ⟨fun i => x (e.symm i),fun i => ?_,fun _ => Iff.rfl⟩
    change x i ↔ x (e.symm (e i))
    rw [e.symm_apply_apply]

def recolor (e : Perm X) (x : Palette X) : Palette X := fun i => x (e.symm i)

theorem wire_forward (e : Perm X) (x : Palette X) : Fits (wire e) x (recolor e x) := by
  intro i
  change x i ↔ x (e.symm (e i))
  rw [e.symm_apply_apply]

theorem wire_back (e : Perm X) (x : Palette X) : Fits (wire e.symm) (recolor e x) x :=
  fun _ => Iff.rfl

theorem matches_iff (e : Perm X) :
    (∀ x y, Fits P x y ↔ Fits Q (recolor e x) (recolor e y)) ↔
      ∀ i j c d, (rows Q).r (e i,c) (e j,d) ↔ (rows P).r (i,c) (j,d) := by
  have ev (c : Bool) (x y : Palette X) (i : X) :
      side c (recolor e x) (recolor e y) (e i) = side c x y i := by
    cases c <;> simp [side,recolor]
  have undo (x : Palette X) : recolor e (recolor e.symm x) = x := by
    funext i
    simp [recolor]
  constructor
  · intro h i j c d
    rw [eq_bits,eq_bits]
    constructor
    · intro k x y hx
      have b := k _ _ ((h x y).mp hx)
      rwa [ev,ev] at b
    · intro k x y hx
      have he := (h (recolor e.symm x) (recolor e.symm y)).mpr (by rwa [undo,undo])
      have b := k _ _ he
      cases c <;> cases d <;> exact b
  · intro h x y
    constructor
    · intro hx
      apply fits_of_bits
      intro a b c d he
      obtain ⟨i,rfl⟩ := e.surjective a
      obtain ⟨j,rfl⟩ := e.surjective b
      rw [ev,ev]
      exact eq_bits.mp ((h _ _ _ _).mp he) _ _ hx
    · intro hy
      apply fits_of_bits
      intro i j c d he
      have b := eq_bits.mp ((h i j c d).mpr he) _ _ hy
      rwa [ev,ev] at b

theorem wire_mul (e : Perm X) :
    wire e.symm * P * wire e = Q ↔
      ∀ x y, Fits P x y ↔ Fits Q (recolor e x) (recolor e y) := by
  constructor
  · rintro rfl x y
    constructor
    · intro h
      exact ⟨y,⟨x,wire_back e x,h⟩,wire_forward e y⟩
    · rintro ⟨v,⟨u,h,k⟩,l⟩
      have hu : u = x := by
        funext i
        have b : x (e.symm (e i)) ↔ u (e.symm (e i)) := h (e i)
        rw [e.symm_apply_apply] at b
        exact propext b.symm
      have hv : v = y := by
        funext i
        exact propext ((l i).trans (wire_forward e y i).symm)
      rwa [hu,hv] at k
  · intro h
    apply fits_ext
    intro x y
    let f := fun z : Palette X => recolor e.symm z
    have undo (z : Palette X) : recolor e (f z) = z := by
      funext i
      simp [f,recolor]
    constructor
    · rintro ⟨v,⟨u,k,l⟩,g⟩
      have a : recolor e u = x := funext fun i => propext (k i).symm
      have b : recolor e v = y := by
        funext i
        exact propext (by simpa [recolor] using g (e.symm i))
      have m := (h u v).mp l
      rwa [a,b] at m
    · intro hxy
      have a := wire_back e (f x)
      have b := wire_forward e (f y)
      rw [undo] at a b
      exact ⟨f y,⟨f x,a,(h _ _).mpr (by rwa [undo,undo])⟩,b⟩

end NormalDiagram
