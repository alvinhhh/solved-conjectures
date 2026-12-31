import ReesFiber
import Mathlib.Data.Fintype.Card

/-!
# The nilpotent branch as irredundant sets of labelled edges

For a family of seeds use all alternating paths, with a nonzero
matrix entry between successive seeds. A path closing across
another matrix entry is forbidden. At finite index sets two
strict orders make decomposition into seeds terminate, even if
one cell carries infinitely many labels.
-/

namespace ReesNormal

variable {I G J : Type} [Group G]

inductive Path (p : J → I → Option G) (B : I → G → J → Prop) :
    I → G → J → Prop where
  | edge {i a l} : B i a l → Path p B i a l
  | join {i a l j b m u} : Path p B i a l → p l j = some u → Path p B j b m →
      Path p B i (a*u*b) m

def build (p : J → I → Option G) (B : I → G → J → Prop) : Space I G J → Prop
  | none => True
  | some (i,a,l) => Path p B i a l

def Split (p : J → I → Option G) (T : Space I G J → Prop)
    (i : I) (a : G) (l : J) : Prop :=
  ∃ (j : I) (m : J) (b u f : G), T (some (i,b,m)) ∧ p m j = some u ∧
    T (some (j,f,l)) ∧ a = b*u*f

def seeds (p : J → I → Option G) (T : Space I G J → Prop) (i : I) (a : G) (l : J) :
    Prop := T (some (i,a,l)) ∧ ¬ Split p T i a l

structure Valid (p : J → I → Option G) (B : I → G → J → Prop) : Prop where
  acyclic : ∀ {i a l}, Path p B i a l → p l i = none
  irredundant : ∀ {i a l}, B i a l → ¬ Split p (build p B) i a l

/-- The first index of the right factor advances strictly. -/
def ColStep (p : J → I → Option G) (T : Space I G J → Prop) (j i : I) : Prop :=
  ∃ l a u, T (some (i,a,l)) ∧ p l j = some u

/-- The last index of the left factor retreats strictly. -/
def RowStep (p : J → I → Option G) (T : Space I G J → Prop) (m l : J) : Prop :=
  ∃ j b u, T (some (j,b,l)) ∧ p m j = some u

variable {p : J → I → Option G} {T : Space I G J → Prop} {B : I → G → J → Prop}
  {i j : I} {a b u : G} {l m : J}

theorem NNormal.factors (t : NNormal p T) (x : T (some (i,a,l))) (e : p l j = some u)
    (y : T (some (j,b,m))) : T (some (i,a*u*b,m)) := by
  simpa only [mul,e,Option.map_some] using t.prod x y

theorem NNormal.columns [Finite I] (t : NNormal p T) (h : ¬ Hits p T) :
    WellFounded (ColStep p T) := by
  let _ : Std.Irrefl (ColStep p T) :=
    ⟨by rintro i ⟨l,a,u,e,f⟩; exact h ⟨i,l,a,u,f,e⟩⟩
  let _ : IsTrans I (ColStep p T) := by
    constructor
    rintro k j i ⟨l,a,u,x,e⟩ ⟨m,b,v,y,f⟩
    exact ⟨l,_,u,t.factors y f x,e⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

theorem NNormal.rows [Finite J] (t : NNormal p T) (h : ¬ Hits p T) :
    WellFounded (RowStep p T) := by
  let _ : Std.Irrefl (RowStep p T) :=
    ⟨by rintro l ⟨i,a,u,e,f⟩; exact h ⟨i,l,a,u,f,e⟩⟩
  let _ : IsTrans J (RowStep p T) := by
    constructor
    rintro r m l ⟨i,a,u,x,e⟩ ⟨j,b,v,y,f⟩
    exact ⟨i,_,u,t.factors x f y,e⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

theorem NNormal.split_path [Finite I] [Finite J] (t : NNormal p T) (h : ¬ Hits p T)
    (i : I) (l : J) (a : G) (x : T (some (i,a,l))) : Path p (seeds p T) i a l := by
  induction i using (t.columns h).induction generalizing l a with
  | h i right =>
    induction l using (t.rows h).induction generalizing a with
    | h l left =>
      by_cases g : Split p T i a l
      · obtain ⟨j,m,b,u,f,y,e,z,rfl⟩ := g
        exact .join (left m ⟨j,f,u,z,e⟩ b y) e (right j ⟨m,b,u,y,e⟩ l f z)
      exact .edge ⟨x,g⟩

theorem NNormal.seed_path (t : NNormal p T) (e : Path p (seeds p T) i a l) :
    T (some (i,a,l)) := by
  induction e with
  | edge g => exact g.1
  | join _ f _ x y => exact t.factors x f y

theorem NNormal.nil_zero (t : NNormal p T) (h : ¬ Hits p T) : T none := by
  obtain ⟨x,z⟩ := t.inhabited
  rcases x with _|⟨i,a,l⟩
  · exact z
  cases e : p l i with
  | none => simpa [mul,e] using t.prod z z
  | some u => exact False.elim (h ⟨i,l,a,u,e,z⟩)

theorem NNormal.rebuild [Finite I] [Finite J] (t : NNormal p T) (h : ¬ Hits p T) :
    T = build p (seeds p T) := by
  funext x
  apply propext
  rcases x with _|⟨i,a,l⟩
  · exact iff_of_true (t.nil_zero h) trivial
  exact ⟨t.split_path h i l a,t.seed_path⟩

theorem NNormal.valid (t : NNormal p T) (h : ¬ Hits p T) : Valid p (seeds p T) := by
  constructor
  · intro i a l x
    cases e : p l i with
    | none => rfl
    | some u => exact False.elim (h ⟨i,l,a,u,e,t.seed_path x⟩)
  rintro i a l g ⟨j,m,b,u,f,x,e,y,q⟩
  exact g.2 ⟨j,m,b,u,f,t.seed_path x,e,t.seed_path y,q⟩

theorem Valid.recover (v : Valid p B) : seeds p (build p B) = B := by
  funext i a l
  apply propext
  constructor
  · rintro ⟨g,h⟩
    change Path p B i a l at g
    cases g with
    | edge e => exact e
    | join x e y => exact False.elim (h ⟨_,_,_,_,_,x,e,y,rfl⟩)
  exact fun g => ⟨Path.edge g,v.irredundant g⟩

theorem Valid.build_normal (v : Valid p B) :
    NNormal p (build p B) ∧ ¬ Hits p (build p B) := by
  have h : ¬ Hits p (build p B) := by
    rintro ⟨i,l,a,u,e,g⟩
    have q := v.acyclic (i := i) (l := l) (a := a) g
    simp [q] at e
  refine ⟨⟨⟨none,trivial⟩,?_,?_⟩,h⟩
  · rintro (_|⟨i,a,l⟩) (_|⟨j,b,m⟩) x y
    · trivial
    · trivial
    · trivial
    cases e : p l j with
    | none => simp [mul,e,build]
    | some u =>
      simp only [mul,e,Option.map_some,build]
      exact Path.join x e y
  intro x y g w
  rcases natural_transfer.mp w with rfl|⟨i,j,l,m,a,b,s,u,c,rfl,rfl,e,_⟩
  · exact g
  exact False.elim (h ⟨i,l,a,s,e,g⟩)

theorem unsupported_iff [Finite I] [Finite J] :
    NNormal p T ∧ ¬ Hits p T ↔ ∃! B, Valid p B ∧ T = build p B := by
  constructor
  · rintro ⟨t,h⟩
    refine ⟨seeds p T,⟨t.valid h,t.rebuild h⟩,?_⟩
    rintro B ⟨v,e⟩
    rw [e,v.recover]
  rintro ⟨B,⟨v,rfl⟩,_⟩
  exact v.build_normal

end ReesNormal
