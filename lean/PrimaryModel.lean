import PositiveExtension
import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.Congruence.Defs
import Mathlib.Tactic.DeriveCountable
import Mathlib.Data.Set.Countable

/-!
# A countable, simple, idempotent-free semigroup with universal primary conjugacy

Each finite collection of requested multiplications and cuts is realized
inside the positive part of a group. In the group of sections modulo
eventual equality on this directed family, the images of the terms
therefore form a positive subsemigroup in which every requested cut
holds. The identity of the enclosing group is absent.
-/

namespace PrimaryModel

open PositiveExtension Multiplicative

inductive Code
  | mul | first | second
  deriving Countable

inductive Term
  | start
  | node (tag : Code) (a b : Term)
  deriving Countable

def height : Term → ℕ
  | .start => 0
  | .node _ a b => height a + height b + 1

abbrev Edge := Term × Term
abbrev Window := Finset Edge

def weight (e : Edge) : ℕ := height e.1 + height e.2

structure Model where
  G : Type
  [grp : Group G]
  P : Cone G
  val : Term → G
  live : ∀ t, P.live (val t)

attribute [instance] Model.grp

def Solves (M : Model) (a b : Term) : Prop :=
  M.val (.node .mul a b) = M.val a * M.val b ∧
  M.val (.node .first a b) * M.val (.node .second a b) = M.val a ∧
  M.val (.node .second a b) * M.val (.node .first a b) = M.val b

def Covers (M : Model) (s : Window) : Prop :=
  ∀ a b, (a,b) ∈ s → Solves M a b

def seed : Model where
  G := Multiplicative ℤ
  grp := inferInstance
  P := {
    live := fun z => 0 < z.toAdd
    mul := fun ha hb => add_pos ha hb
    avoid_one := lt_irrefl (0 : ℤ) }
  val := fun _ => ofAdd 1
  live := fun _ => by exact Int.zero_lt_one

section update

variable {G : Type} [Group G] {M : Model} (f : M.G →* G)
    (a b : Term) (g h : G)

def outcome : Code → G
  | .mul => f (M.val a) * f (M.val b)
  | .first => g
  | .second => h

noncomputable def extend (t : Term) : G := by
  classical
  exact match t with
  | .start => f (M.val .start)
  | .node k u v => if (u,v) = (a,b) then outcome f a b g h k else f (M.val t)

theorem extend_small (t : Term) (w : height t ≤ weight (a,b)) :
    extend f a b g h t = f (M.val t) := by
  cases t with
  | start => rfl
  | node k u v =>
    have n : (u,v) ≠ (a,b) := by
      rintro e
      cases e
      exact Nat.not_succ_le_self _ w
    simp only [extend,ite_eq_right n]

theorem extend_other (u v : Term) (k : Code) (n : (u,v) ≠ (a,b)) :
    extend f a b g h (.node k u v) = f (M.val (.node k u v)) := by
  simp only [extend,ite_eq_right n]

theorem extend_self (k : Code) :
    extend f a b g h (.node k a b) = outcome f a b g h k := by
  simp [extend]

theorem extend_live (Q : Cone G) (p : ∀ x, M.P.live x → Q.live (f x))
    (u : Q.live g) (v : Q.live h) (t : Term) : Q.live (extend f a b g h t) := by
  cases t with
  | start => exact p _ (M.live _)
  | node k c d =>
    by_cases n : (c,d) = (a,b)
    · cases n
      rw [extend_self]
      cases k
      · exact Q.mul (p _ (M.live _)) (p _ (M.live _))
      · exact u
      · exact v
    rw [extend_other f a b g h c d k n]
    exact p _ (M.live _)

end update

theorem finite_solutions (s : Window) : ∃ M, Covers M s := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases n : s.Nonempty
    · obtain ⟨⟨a,b⟩,ab,mx⟩ := Finset.exists_max_image s weight n
      obtain ⟨M,sol⟩ := ih (s.erase (a,b)) (Finset.erase_ssubset ab)
      obtain ⟨G,j,Q,f,g,h,_,p,u,v,r,t⟩ := adjoin (M.live a) (M.live b)
      let N : Model := @Model.mk G j Q (extend f a b g h) (extend_live f a b g h Q p u v)
      have old (c d : Term) (e : (c,d) ∈ s) :
          N.val c = f (M.val c) ∧ N.val d = f (M.val d) := by
        have w : height c + height d ≤ weight (a,b) := mx (c,d) e
        exact ⟨extend_small f a b g h _ ((Nat.le_add_right _ _).trans w),
          extend_small f a b g h _ ((Nat.le_add_left _ _).trans w)⟩
      refine ⟨N,?_⟩
      intro c d e
      obtain ⟨l,k⟩ := old _ _ e
      unfold Solves
      rw [l,k]
      by_cases z : (c,d) = (a,b)
      · cases z
        dsimp only [N]
        rw [extend_self,extend_self,extend_self]
        exact ⟨rfl,r,t⟩
      obtain ⟨hm,hf,hs⟩ := sol c d (Finset.mem_erase.mpr ⟨z,e⟩)
      dsimp only [N]
      rw [extend_other f a b g h c d .mul z,extend_other f a b g h c d .first z,
        extend_other f a b g h c d .second z,hm]
      exact ⟨map_mul f _ _, (map_mul f _ _).symm.trans (congrArg f hf),
        (map_mul f _ _).symm.trans (congrArg f hs)⟩
    exact ⟨seed,fun _ _ h => (n ⟨_,h⟩).elim⟩

noncomputable def model (s : Window) : Model := Classical.choose (finite_solutions s)

theorem covers (s : Window) : Covers (model s) s :=
  Classical.choose_spec (finite_solutions s)

abbrev Sections := ∀ s : Window, (model s).G

def eventual : Con Sections where
  r := fun f g => ∃ s : Window, ∀ t, s ⊆ t → f t = g t
  iseqv := by
    classical
    refine ⟨fun _ => ⟨∅,fun _ _ => rfl⟩,?_,?_⟩
    · rintro _ _ ⟨s,h⟩
      exact ⟨s,fun t e => (h t e).symm⟩
    · rintro _ _ _ ⟨s,h⟩ ⟨u,k⟩
      exact ⟨s ∪ u,fun t e => (h t (Finset.union_subset_iff.mp e).1).trans
        (k t (Finset.union_subset_iff.mp e).2)⟩
  mul' := by
    classical
    rintro f g a b ⟨s,h⟩ ⟨u,k⟩
    refine ⟨s ∪ u,fun t e => ?_⟩
    exact congrArg₂ (·*·) (h t (Finset.union_subset_iff.mp e).1)
      (k t (Finset.union_subset_iff.mp e).2)

abbrev Ambient := eventual.Quotient

noncomputable def val (x : Term) : Ambient :=
  eventual.mk' (fun s => (model s).val x)

theorem not_one (x : Term) : val x ≠ 1 := by
  intro h
  have e : eventual (fun s => (model s).val x) 1 :=
    (Con.eq eventual).mp h
  obtain ⟨s,k⟩ := e
  exact Cone.nontrivial ((model s).live x) (k s (Finset.Subset.refl _))

theorem solved (a b : Term) :
    val (.node .mul a b) = val a * val b ∧
    val (.node .first a b)*val (.node .second a b) = val a ∧
    val (.node .second a b)*val (.node .first a b) = val b := by
  classical
  have h (t : Window) (e : ({(a,b)} : Window) ⊆ t) : Solves (model t) a b :=
    covers t a b (e (Finset.mem_singleton_self _))
  refine ⟨(Con.eq eventual).mpr ?_,(Con.eq eventual).mpr ?_,(Con.eq eventual).mpr ?_⟩
  · exact ⟨{(a,b)},fun t e => (h t e).1⟩
  · exact ⟨{(a,b)},fun t e => (h t e).2.1⟩
  · exact ⟨{(a,b)},fun t e => (h t e).2.2⟩

noncomputable def carrier : Subsemigroup Ambient where
  carrier := Set.range val
  mul_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨.node .mul a b,(solved a b).1⟩

def Full (S : Type) [Semigroup S] : Prop :=
  ∀ x y : S, ∃ g h : S, g*h = x ∧ h*g = y

def Simple (S : Type) [Semigroup S] : Prop :=
  ∀ x y : S, ∃ u v : S, u*x*v = y

theorem full : Full carrier := by
  rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩
  refine ⟨⟨_,.node .first a b,rfl⟩,⟨_,.node .second a b,rfl⟩,
    Subtype.ext (solved a b).2.1,Subtype.ext (solved a b).2.2⟩

theorem full_simple {S : Type} [Semigroup S] (p : Full S) : Simple S := by
  intro x y
  obtain ⟨a,b,_,t⟩ := p x y
  obtain ⟨u,v,c,d⟩ := p a b
  obtain ⟨g,h,l,k⟩ := p x u
  refine ⟨v*h,g*v,?_⟩
  calc
    v*h*x*(g*v) = v*(h*g)*(h*g)*v := by rw [← l]; simp only [mul_assoc]
    _ = y := by rw [k,mul_assoc (v*u),c,d,t]

theorem countable_construction :
    ∃ (G : Type) (_ : Group G) (S : Subsemigroup G), Nonempty S ∧
      Countable S ∧ (1 : G) ∉ S ∧ (∀ x : S, x*x ≠ x) ∧ Full S ∧ Simple S := by
  have n : (1 : Ambient) ∉ carrier := by
    rintro ⟨a,k⟩
    exact not_one a k
  refine ⟨Ambient,inferInstance,carrier,⟨⟨_,Term.start,rfl⟩⟩,
    Set.countable_range val,n,?_,full,full_simple full⟩
  intro x h
  have e : x.val * x.val = x.val := congrArg Subtype.val h
  have q : x.val = 1 := mul_left_cancel (e.trans (mul_one x.val).symm)
  exact n (q ▸ x.property)

end PrimaryModel
