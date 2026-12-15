import ActionProject
import InnerDefs
import Mathlib.Algebra.Group.Action.Basic

namespace ActionTable
open InnerMatrix

/-- Endomorphisms of the given action, with right-to-left function composition. -/
structure Equivariant (G X : Type) [Group G] [MulAction G X] where
  val : X → X
  comm : ∀ (u : G) (i : X), val (u • i) = u • val i

variable {G X : Type} [Group G] [MulAction G X]

theorem map_ext {x y : Equivariant G X} (he : x.val = y.val) : x = y := by
  cases x
  cases y
  congr

instance actionMonoid : Monoid (Equivariant G X) where
  one := ⟨id,fun _ _ => rfl⟩
  mul x y := ⟨x.val ∘ y.val,fun u i => by simp only [Function.comp_apply,y.comm,x.comm]⟩
  one_mul _ := map_ext rfl
  mul_one _ := map_ext rfl
  mul_assoc _ _ _ := map_ext rfl

/-- On two positions within the same layer we require equivariance. -/
def orbitTest (G : Type) [Group G] [MulAction G X] (i a j b : X) : Prop :=
  ∀ u : G, u • i = j → u • a = b

/-- Two positions joined across layers must carry mutually inverse values. -/
def wires (g h : Equivariant G X) : PairTable X
  | .inl i, a, .inl j, b => orbitTest G i a j b
  | .inr i, a, .inr j, b => orbitTest G i a j b
  | .inl i, a, .inr j, b => g.val j = i ∨ h.val i = j → h.val a = b ∧ g.val b = a
  | .inr _, _, .inl _, _ => True

private theorem vote_transport (f : X → X) {a b c : X}
    (e : f b = f c → b = c) : f (vote a b c) = vote (f a) (f b) (f c) := by
  classical
  by_cases h : b = c
  · simp [vote,h]
  · simp [vote,h,mt e h]

private theorem orbit_closed (G : Type) [Group G] [MulAction G X] (i j : X) :
    Closed (fun a b => orbitTest G i a j b) := by
  intro a b c d e f p q r u hu
  rw [← p u hu,← q u hu,← r u hu]
  exact vote_transport (fun x => u • x) (fun hu => MulAction.injective u hu)

theorem wires_ok (g h : Equivariant G X) : Regular (initial (wires g h)) := by
  apply initial_ok
  intro i j
  cases i with
  | inr i =>
    cases j with
    | inl => intro a b c d e f _ _ _; trivial
    | inr j => exact orbit_closed G i j
  | inl i =>
    cases j with
    | inl j => exact orbit_closed G i j
    | inr j =>
      intro a b c d e f p q r t
      obtain ⟨ha,gb⟩ := p t
      obtain ⟨hc,gd⟩ := q t
      obtain ⟨he,gf⟩ := r t
      constructor
      · have inv : h.val c = h.val e → c = e := by
          intro z
          rw [hc,he] at z
          exact gd.symm.trans ((congrArg g.val z).trans gf)
        rw [vote_transport h.val inv,ha,hc,he]
      · have inv : g.val d = g.val f → d = f := by
          intro z
          rw [gd,gf] at z
          exact hc.symm.trans ((congrArg h.val z).trans he)
        rw [vote_transport g.val inv,gb,gd,gf]

noncomputable def generator [Fintype X] (g h : Equivariant G X) : PairTable X :=
  normalize (initial (wires g h))

theorem generator_exact [Fintype X] (g h : Equivariant G X) :
    Exact (generator g h) := normalize_exact (wires_ok g h)

theorem wire_spec (g h x y : Equivariant G X) :
    Fits (wires g h) (Sum.elim x.val y.val) ↔ (phi g h).rel x y := by
  constructor
  · intro p
    have cross : ∀ i j, g.val j = i ∨ h.val i = j →
        h.val (x.val i) = y.val j ∧ g.val (y.val j) = x.val i :=
      fun i j => p (.inl i) (.inr j)
    refine ⟨map_ext ?_,map_ext ?_,map_ext ?_⟩
    · funext i
      change g.val (h.val (x.val i)) = x.val i
      obtain ⟨a,b⟩ := cross i (h.val i) (Or.inr rfl)
      rw [a,b]
    · funext i
      have e := (cross (g.val (h.val i)) (h.val i) (Or.inl rfl)).2
      exact e.symm.trans (cross i (h.val i) (Or.inr rfl)).2
    · funext i
      exact (cross (g.val i) i (Or.inl rfl)).1
  · rintro ⟨l,r,o⟩
    have left (i : X) : g.val (h.val (x.val i)) = x.val i :=
      congrArg (fun z => Equivariant.val z i) l
    have right (i : X) : x.val (g.val (h.val i)) = x.val i :=
      congrArg (fun z => Equivariant.val z i) r
    have out (j : X) : h.val (x.val (g.val j)) = y.val j :=
      congrArg (fun z => Equivariant.val z j) o
    intro i j
    cases i with
    | inr i =>
      cases j with
      | inl => trivial
      | inr j => exact fun u e => by rw [← e]; exact (y.comm u i).symm
    | inl i =>
      cases j with
      | inl j => exact fun u e => by rw [← e]; exact (x.comm u i).symm
      | inr j =>
        change g.val j = i ∨ h.val i = j →
          h.val (x.val i) = y.val j ∧ g.val (y.val j) = x.val i
        intro e
        have he : h.val (x.val i) = y.val j := by
          rcases e with e|e
          · rw [← e,out]
          · rw [← e,← out,right]
        exact ⟨he, by rw [← he,left]⟩

/-- A table represents a graph exactly, excluding even spurious assignments
    of values that would fail to be equivariant. -/
def Represents (T : PairTable X) (r : Graph (Equivariant G X)) : Prop :=
  Exact T ∧ ∀ x y : X → X, Fits T (Sum.elim x y) ↔
    ∃ a b : Equivariant G X, a.val = x ∧ b.val = y ∧ r.rel a b

theorem generator_spec [Fintype X] (g h : Equivariant G X) :
    Represents (generator g h) (phi g h) := by
  refine ⟨generator_exact g h,?_⟩
  intro x y
  rw [generator,fits_normalize,fits_initial]
  constructor
  · intro p
    let a : Equivariant G X := ⟨x,fun u i =>
      (show u • x i = x (u • i) from p (.inl i) (.inl (u • i)) u rfl).symm⟩
    let b : Equivariant G X := ⟨y,fun u i =>
      (show u • y i = y (u • i) from p (.inr i) (.inr (u • i)) u rfl).symm⟩
    exact ⟨a,b,rfl,rfl,(wire_spec g h a b).mp p⟩
  · rintro ⟨a,b,rfl,rfl,p⟩
    exact (wire_spec g h a b).mpr p

end ActionTable

#print axioms ActionTable.map_ext
#print axioms ActionTable.wires_ok
#print axioms ActionTable.generator_exact
#print axioms ActionTable.wire_spec
#print axioms ActionTable.generator_spec
