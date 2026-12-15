import InnerDefs
import Mathlib.Algebra.Group.End

namespace TransformCode
open InnerMatrix

variable {X : Type} {S : Submonoid (Function.End X)}

/-- Restrictions on the image and kernel, and the two sandwich factors. -/
structure Code (S : Submonoid (Function.End X)) where
  A : Set X
  R : X → X → Prop
  g : S
  h : S

def Fits (T : Code S) (x : S) : Prop :=
  (∀ i : X, x.val i ∈ T.A) ∧ ∀ i j, T.R i j → x.val i = x.val j

def act (T : Code S) (x : S) : S := T.h * x * T.g

def read (T : Code S) : Graph S := ⟨fun x y => Fits T x ∧ act T x = y⟩

def basic (g h : S) : Code S where
  A := {i | g.val (h.val i) = i}
  R := fun i j => j = g.val (h.val i)
  g := g
  h := h

/-- Apply T and then U. Pair constraints on equal input values are pushed
along T.g. No enumeration of transformations is used here. -/
def join (T U : Code S) : Code S where
  A := {i | i ∈ T.A ∧ T.h.val i ∈ U.A}
  R := fun i j => T.R i j ∨ ∃ k l, U.R k l ∧ T.g.val k = i ∧ T.g.val l = j
  g := T.g * U.g
  h := U.h * T.h

inductive Generated (S : Submonoid (Function.End X)) : Code S → Prop where
  | basic (g h : S) : Generated S (TransformCode.basic g h)
  | join {T U : Code S} : Generated S T → Generated S U → Generated S (TransformCode.join T U)

def Valid (T : Code S) : Prop :=
  ∀ x, Fits T x → (∀ i, T.g.val (T.h.val (x.val i)) = x.val i) ∧
    ∀ i, x.val (T.g.val (T.h.val i)) = x.val i

theorem basic_valid (g h : S) : Valid (basic g h) :=
  fun _ hx => ⟨hx.1,fun i => (hx.2 i _ rfl).symm⟩

theorem basic_spec (g h : S) : read (basic g h) = phi g h := by
  apply Graph.ext
  funext x y
  apply propext
  constructor
  · rintro ⟨hx,e⟩
    obtain ⟨hl,hr⟩ := basic_valid g h x hx
    exact ⟨Subtype.ext (funext hl),Subtype.ext (funext hr),e⟩
  · rintro ⟨hl,hr,e⟩
    refine ⟨⟨fun i => congrArg (fun t : S => t.val i) hl,?_⟩,e⟩
    intro i j f
    change j = g.val (h.val i) at f
    subst j
    exact congrArg (fun t : S => t.val i) hr.symm

theorem pull (T : Code S) (h : Valid T) (x : S) (hx : Fits T x) (i : X) :
    (act T x).val (T.h.val i) = T.h.val (x.val i) :=
  congrArg T.h.val ((h x hx).2 i)

theorem push (T : Code S) (h : Valid T) (x : S) (hx : Fits T x) (i : X) :
    T.g.val ((act T x).val i) = x.val (T.g.val i) :=
  (h x hx).1 _

theorem join_fits (T U : Code S) (h : Valid T) (x : S) :
    Fits (join T U) x ↔ Fits T x ∧ Fits U (act T x) := by
  constructor
  · rintro ⟨ha,hr⟩
    have hx : Fits T x := ⟨fun i => (ha i).1,fun i j e => hr i j (.inl e)⟩
    refine ⟨hx,fun i => (ha (T.g.val i)).2,?_⟩
    intro i j e
    exact congrArg T.h.val (hr _ _ (.inr ⟨i,j,e,rfl,rfl⟩))
  · rintro ⟨hx,hy⟩
    refine ⟨fun i => ⟨hx.1 i,?_⟩,?_⟩
    · rw [← pull T h x hx i]
      exact hy.1 _
    · rintro i j (e | ⟨k,l,e,rfl,rfl⟩)
      · exact hx.2 _ _ e
      · rw [← push T h x hx k,← push T h x hx l,hy.2 k l e]

theorem join_valid (T U : Code S) (h : Valid T) (k : Valid U) : Valid (join T U) := by
  intro x hx
  obtain ⟨a,b⟩ := (join_fits T U h x).mp hx
  obtain ⟨hl,hr⟩ := h x a
  obtain ⟨kl,kr⟩ := k _ b
  constructor
  · intro i
    change T.g.val (U.g.val (U.h.val (T.h.val (x.val i)))) = x.val i
    rw [← pull T h x a i,kl,pull T h x a i,hl]
  · intro i
    change x.val (T.g.val (U.g.val (U.h.val (T.h.val i)))) = x.val i
    rw [← push T h x a (U.g.val _),kr,push T h x a (T.h.val i),hr]

theorem valid {T : Code S} (h : Generated S T) : Valid T := by
  induction h with
  | basic g k => exact basic_valid g k
  | join _ _ a b => exact join_valid _ _ a b

theorem act_join (T U : Code S) (x : S) : act (join T U) x = act U (act T x) := by
  change U.h * T.h * x * (T.g * U.g) = U.h * (T.h * x * T.g) * U.g
  simp only [mul_assoc]

theorem join_spec (T U : Code S) (h : Generated S T) :
    read (join T U) = read T * read U := by
  apply Graph.ext
  funext x z
  apply propext
  change (Fits (join T U) x ∧ act (join T U) x = z) ↔
    ∃ y, (Fits T x ∧ act T x = y) ∧ Fits U y ∧ act U y = z
  rw [join_fits T U (valid h),act_join]
  simp [and_assoc]

end TransformCode

#print axioms TransformCode.basic_valid
#print axioms TransformCode.basic_spec
#print axioms TransformCode.pull
#print axioms TransformCode.push
#print axioms TransformCode.join_fits
#print axioms TransformCode.join_valid
#print axioms TransformCode.valid
#print axioms TransformCode.act_join
#print axioms TransformCode.join_spec
