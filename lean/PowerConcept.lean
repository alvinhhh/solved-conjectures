import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Finset.Dedup

/-!
# Positive power tests for semigroup conjugacy

All witnesses range over the given semigroup. Degrees are stored one
below their exponent, so the first word is x, even without an identity.
-/

namespace PowerRelation

variable {S : Type} [Semigroup S]

def word (x : S) : ℕ → S
  | 0 => x
  | k+1 => word x k * x

def Otto (x y : S) : Prop := ∃ g h : S, x*g = g*y ∧ y*h = h*x

def Inner (x y : S) : Prop :=
  ∃ g h : S, x*g = g*y ∧ y*h = h*x ∧ h*x*g = y ∧ g*y*h = x

def Natural (x y : S) : Prop := x = y ∨ Inner x y

def Powers (A : Finset ℕ) (x y : S) : Prop :=
  Otto x y ∧ ∀ a ∈ A, Natural (word x a) (word y a)

def TwoCase (A : Finset ℕ) (x y : S) : Prop :=
  x = y ∨ (Otto x y ∧ ∀ a ∈ A, Inner (word x a) (word y a))

variable {x y z g h : S} {A B : Finset ℕ}

theorem word_add (x : S) (d k : ℕ) : word x (d+k+1) = word x d * word x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc,word,ih,mul_assoc,word]

theorem word_comp (x : S) (a k : ℕ) : word (word x a) k = word x ((a+1)*(k+1)-1) := by
  induction k with
  | zero => simp [word]
  | succ k ih =>
    rw [word,ih,← word_add]
    congr 1
    rw [Nat.mul_succ (a+1) (k+1)]
    have v : 0 < (a+1)*(k+1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    omega

theorem word_comm (x : S) (a b : ℕ) : word (word x a) b = word (word x b) a := by
  rw [word_comp,word_comp,Nat.mul_comm]

theorem word_power {M : Type} [Monoid M] (x : M) (a : ℕ) : word x a = x^(a+1) := by
  induction a with
  | zero => exact (pow_one x).symm
  | succ k ih => rw [word,ih,pow_succ x (k+1)]

theorem word_slide (e : x*g = g*y) (a : ℕ) : word x a * g = g * word y a := by
  induction a with
  | zero => exact e
  | succ k ih =>
    rw [word,word,mul_assoc,e,← mul_assoc,ih,mul_assoc]

theorem word_transport (e : x*g = g*y) (b : h*x*g = y) (a : ℕ) :
    h * word x a * g = word y a := by
  induction a with
  | zero => exact b
  | succ k ih =>
    rw [word,word,← mul_assoc h,mul_assoc (h * word x k) x g,e,← mul_assoc,ih]

theorem Otto.refl (x : S) : Otto x x := ⟨x,x,rfl,rfl⟩

theorem Otto.symm (e : Otto x y) : Otto y x := by
  obtain ⟨a,b,u,v⟩ := e
  exact ⟨b,a,v,u⟩

theorem Otto.trans (e : Otto x y) (f : Otto y z) : Otto x z := by
  obtain ⟨a,b,u,v⟩ := e
  obtain ⟨c,d,s,t⟩ := f
  exact ⟨a*c,d*b,by rw [← mul_assoc,u,mul_assoc,s,mul_assoc],
    by rw [← mul_assoc,t,mul_assoc,v,mul_assoc]⟩

theorem Otto.power (e : Otto x y) (a : ℕ) : Otto (word x a) (word y a) := by
  obtain ⟨b,c,u,v⟩ := e
  exact ⟨b,c,word_slide u a,word_slide v a⟩

theorem Inner.symm (e : Inner x y) : Inner y x := by
  obtain ⟨a,b,u,v,s,t⟩ := e
  exact ⟨b,a,v,u,t,s⟩

theorem Inner.trans (e : Inner x y) (f : Inner y z) : Inner x z := by
  obtain ⟨a,b,u,v,l,r⟩ := e
  obtain ⟨c,d,s,t,m,n⟩ := f
  refine ⟨a*c,d*b,by rw [← mul_assoc,u,mul_assoc,s,mul_assoc],
    by rw [← mul_assoc,t,mul_assoc,v,mul_assoc],?_,?_⟩
  · calc
      d*b*x*(a*c) = d*(b*x*a)*c := by simp only [mul_assoc]
      _ = z := by rw [l,m]
  · calc
      a*c*z*(d*b) = a*(c*z*d)*b := by simp only [mul_assoc]
      _ = x := by rw [n,r]

theorem Inner.power (e : Inner x y) (a : ℕ) : Inner (word x a) (word y a) := by
  obtain ⟨b,c,u,v,s,t⟩ := e
  exact ⟨b,c,word_slide u a,word_slide v a,word_transport u s a,word_transport v t a⟩

theorem Inner.otto (e : Inner x y) : Otto x y := by
  obtain ⟨a,b,u,v,_⟩ := e
  exact ⟨a,b,u,v⟩

theorem Natural.symm (e : Natural x y) : Natural y x := e.imp Eq.symm Inner.symm

theorem Natural.trans (e : Natural x y) (f : Natural y z) : Natural x z := by
  rcases e with rfl|e
  · exact f
  rcases f with rfl|f
  · exact Or.inr e
  exact Or.inr (e.trans f)

theorem Natural.power (e : Natural x y) (a : ℕ) : Natural (word x a) (word y a) :=
  e.imp (congrArg (fun t => word t a)) (fun u => u.power a)

theorem natural_le_two (e : Natural x y) (A : Finset ℕ) : TwoCase A x y :=
  e.imp_right (fun h => ⟨h.otto,fun a _ => h.power a⟩)

theorem two_le_powers (e : TwoCase A x y) : Powers A x y := by
  rcases e with rfl|⟨a,b⟩
  · exact ⟨Otto.refl _,fun _ _ => Or.inl rfl⟩
  · exact ⟨a,fun i hi => Or.inr (b i hi)⟩

theorem two_equiv (A : Finset ℕ) (S : Type) [Semigroup S] :
    Equivalence (TwoCase (S := S) A) := by
  constructor
  · exact fun _ => Or.inl rfl
  · exact fun {_ _} e => e.imp Eq.symm (fun h => ⟨h.1.symm,fun i u => (h.2 i u).symm⟩)
  · intro a b c e f
    rcases e with rfl|⟨g,h⟩
    · exact f
    rcases f with rfl|⟨k,l⟩
    · exact Or.inr ⟨g,h⟩
    exact Or.inr ⟨g.trans k,fun i u => (h i u).trans (l i u)⟩

theorem powers_equiv (A : Finset ℕ) (S : Type) [Semigroup S] :
    Equivalence (Powers (S := S) A) :=
  ⟨fun _ => ⟨Otto.refl _,fun _ _ => Or.inl rfl⟩,
    fun {_ _} e => ⟨e.1.symm,fun i h => (e.2 i h).symm⟩,
    fun {_ _ _} e f => ⟨e.1.trans f.1,fun i h => (e.2 i h).trans (f.2 i h)⟩⟩

theorem TwoCase.power (e : TwoCase A x y) (k : ℕ) : TwoCase A (word x k) (word y k) := by
  rcases e with rfl|⟨a,b⟩
  · exact Or.inl rfl
  refine Or.inr ⟨a.power k,fun i h => ?_⟩
  rw [word_comm x,word_comm y]
  exact (b i h).power k

theorem Powers.power (e : Powers A x y) (k : ℕ) : Powers A (word x k) (word y k) := by
  refine ⟨e.1.power k,fun i h => ?_⟩
  rw [word_comm x,word_comm y]
  exact (e.2 i h).power k

/-- Every requested exponent in B is a multiple of one in A. -/
def Covers (A B : Finset ℕ) : Prop := ∀ b ∈ B, ∃ a ∈ A, a+1 ∣ b+1

theorem cover_index {a b : ℕ} (h : a+1 ∣ b+1) :
    ∃ k, ∀ x : S, word x b = word (word x a) k := by
  obtain ⟨k,h⟩ := h
  cases k with
  | zero => simp at h
  | succ k =>
    refine ⟨k,fun x => ?_⟩
    rw [word_comp,← h,Nat.add_sub_cancel]

theorem two_mono (h : Covers A B) (e : TwoCase A x y) : TwoCase B x y := by
  rcases e with rfl|⟨a,t⟩
  · exact Or.inl rfl
  refine Or.inr ⟨a,fun b w => ?_⟩
  obtain ⟨i,u,d⟩ := h b w
  obtain ⟨k,v⟩ := cover_index (S := S) d
  rw [v x,v y]
  exact (t i u).power k

theorem powers_mono (h : Covers A B) (e : Powers A x y) : Powers B x y := by
  refine ⟨e.1,fun b w => ?_⟩
  obtain ⟨i,u,d⟩ := h b w
  obtain ⟨k,v⟩ := cover_index (S := S) d
  rw [v x,v y]
  exact (e.2 i u).power k

end PowerRelation

/-!
# Agreement on groups and preservation by homomorphisms

Group conjugacy is written as existence of a group element g with xg = gy.
The two definitions use the same witnesses under a homomorphism.
-/

namespace PowerRelation

variable {S T : Type} [Semigroup S] [Semigroup T]
variable {x y : S} {A : Finset ℕ}

theorem map_word (f : S → T) (hf : ∀ u v, f (u*v) = f u*f v) (x : S) (a : ℕ) :
    f (word x a) = word (f x) a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [word,hf,ih,word]

theorem Otto.map (e : Otto x y) (f : S → T) (hf : ∀ u v, f (u*v) = f u*f v) :
    Otto (f x) (f y) := by
  obtain ⟨g,h,l,r⟩ := e
  exact ⟨f g,f h,by rw [← hf,l,hf],by rw [← hf,r,hf]⟩

theorem Inner.map (e : Inner x y) (f : S → T) (hf : ∀ u v, f (u*v) = f u*f v) :
    Inner (f x) (f y) := by
  obtain ⟨g,h,l,r,a,b⟩ := e
  exact ⟨f g,f h,by rw [← hf,l,hf],by rw [← hf,r,hf],
    by rw [← hf,← hf,a],by rw [← hf,← hf,b]⟩

theorem TwoCase.map (e : TwoCase A x y) (f : S → T) (hf : ∀ u v, f (u*v) = f u*f v) :
    TwoCase A (f x) (f y) := by
  rcases e with rfl|⟨l,r⟩
  · exact Or.inl rfl
  refine Or.inr ⟨l.map f hf,fun a h => ?_⟩
  rw [← map_word f hf,← map_word f hf]
  exact (r a h).map f hf

theorem Powers.map (e : Powers A x y) (f : S → T) (hf : ∀ u v, f (u*v) = f u*f v) :
    Powers A (f x) (f y) := by
  refine ⟨e.1.map f hf,fun a h => ?_⟩
  rw [← map_word f hf,← map_word f hf]
  exact (e.2 a h).imp (congrArg f) (fun p => p.map f hf)

theorem mono_equal {M : Type} [Monoid M] (a : M) : Inner a a := by
  exact ⟨1,1,by simp,by simp,by simp,by simp⟩

theorem mono_iff {M : Type} [Monoid M] (A : Finset ℕ) (x y : M) :
    TwoCase A x y ↔ Powers A x y := by
  refine ⟨two_le_powers,fun h => Or.inr ⟨h.1,fun a ha => ?_⟩⟩
  rcases h.2 a ha with e|e
  · rw [e]
    exact mono_equal _
  exact e

def Conjugate {G : Type} [Group G] (x y : G) : Prop := ∃ g, x * g = g * y

variable {G : Type} [Group G]

theorem inner_group {u v : G} : Inner u v ↔ Conjugate u v := by
  constructor
  · rintro ⟨g,_,e,_⟩
    exact ⟨g,e⟩
  rintro ⟨g,e⟩
  have a : g⁻¹ * u * g = v := by rw [mul_assoc,e,inv_mul_cancel_left]
  have b : v * g⁻¹ = g⁻¹ * u := by rw [← a,mul_inv_cancel_right]
  exact ⟨g,g⁻¹,e,b,a,by rw [← e,mul_inv_cancel_right]⟩

theorem powers_group (A : Finset ℕ) (u v : G) : Powers A u v ↔ Conjugate u v := by
  constructor
  · rintro ⟨⟨g,_,e,_⟩,_⟩
    exact ⟨g,e⟩
  intro h
  exact two_le_powers (natural_le_two (Or.inr (inner_group.mpr h)) A)

theorem two_group (A : Finset ℕ) (u v : G) : TwoCase A u v ↔ Conjugate u v :=
  (mono_iff A u v).trans (powers_group A u v)

end PowerRelation

/-! # Power tests on the nonzero part of a group with zero -/

namespace PowerRelation

variable {G : Type} [Group G]

theorem universal_otto {M : Type} [SemigroupWithZero M] (u v : M) : Otto u v :=
  ⟨0,0,by simp,by simp⟩

theorem word_coe (x : G) (a : ℕ) :
    word (x : WithZero G) a = (↑(x^(a+1)) : WithZero G) := by
  rw [← word_power]
  exact (map_word (fun g : G => (g : WithZero G)) WithZero.coe_mul x a).symm

theorem unit_inner (x y : G) :
    Inner (x : WithZero G) (y : WithZero G) ↔ Conjugate x y := by
  constructor
  · rintro ⟨g,h,eq,_,e,_⟩
    have hn : g ≠ 0 := by
      intro hz
      rw [hz,mul_zero] at e
      exact WithZero.coe_ne_zero e.symm
    refine ⟨WithZero.unzero hn,WithZero.coe_inj.mp ?_⟩
    rw [WithZero.coe_mul,WithZero.coe_mul,WithZero.coe_unzero]
    exact eq
  intro e
  exact (inner_group.mpr e).map (fun g : G => (g : WithZero G)) WithZero.coe_mul

theorem unit_natural (x y : G) :
    Natural (x : WithZero G) (y : WithZero G) ↔ Conjugate x y := by
  refine ⟨?_,fun e => Or.inr ((unit_inner x y).mpr e)⟩
  rintro (e|e)
  · exact ⟨1,by rw [WithZero.coe_inj.mp e,mul_one,one_mul]⟩
  exact (unit_inner x y).mp e

theorem unit_powers (A : Finset ℕ) (x y : G) :
    Powers A (x : WithZero G) (y : WithZero G) ↔
      ∀ a ∈ A, Conjugate (x^(a+1)) (y^(a+1)) := by
  simp only [Powers,word_coe,unit_natural,universal_otto,true_and]

theorem unit_two (A : Finset ℕ) (x y : G) :
    TwoCase A (x : WithZero G) (y : WithZero G) ↔
      ∀ a ∈ A, Conjugate (x^(a+1)) (y^(a+1)) :=
  (mono_iff A _ _).trans (unit_powers A x y)

end PowerRelation

/-!
# Word equations and existential positive formulas

Variables 0 and 1 denote the input pair. Quantifying shifts indices by one.
Primitive positive formulas have conjunction and witnesses but no disjunction.
-/

namespace PowerRelation

inductive Term where
  | var (i : ℕ)
  | mul (p q : Term)

inductive Formula where
  | atom (p q : Term)
  | both (p q : Formula)
  | either (p q : Formula)
  | bind (p : Formula)

def Formula.PP : Formula → Prop
  | atom _ _ => True
  | both p q => p.PP ∧ q.PP
  | either _ _ => False
  | bind p => p.PP

variable {S T : Type} [Semigroup S] [Semigroup T]

def Term.eval (v : ℕ → S) : Term → S
  | var i => v i
  | mul p q => p.eval v * q.eval v

def push {α : Type} (x : α) (v : ℕ → α) : ℕ → α
  | 0 => x
  | n+1 => v n

def Formula.Holds : Formula → (ℕ → S) → Prop
  | atom p q, v => p.eval v = q.eval v
  | both p q, v => p.Holds v ∧ q.Holds v
  | either p q, v => p.Holds v ∨ q.Holds v
  | bind p, v => ∃ g, p.Holds (push g v)

def together {α β : Type} (v : ℕ → α) (u : ℕ → β) (i : ℕ) := (v i,u i)

theorem Term.prod_eval (v : ℕ → S) (u : ℕ → T) (p : Term) :
    p.eval (together v u) = (p.eval v,p.eval u) := by
  induction p with
  | var => rfl
  | mul p q a b => rw [eval,a,b]; rfl

theorem pp_product {p : Formula} (h : p.PP) {v : ℕ → S} {u : ℕ → T}
    (a : p.Holds v) (b : p.Holds u) : p.Holds (together v u) := by
  induction p generalizing v u with
  | atom p q => rw [Formula.Holds,Term.prod_eval,Term.prod_eval]; exact Prod.ext a b
  | both p q ha hb => exact ⟨ha h.1 a.1 b.1,hb h.2 a.2 b.2⟩
  | either => exact False.elim h
  | bind p ih =>
    obtain ⟨x,hx⟩ := a
    obtain ⟨y,hy⟩ := b
    have e : push (x,y) (together v u) = together (push x v) (push y u) := by
      funext i
      cases i <;> rfl
    exact ⟨(x,y),e.symm ▸ ih h hx hy⟩

open Term Formula

def rep (x : Term) : ℕ → Term
  | 0 => x
  | n+1 => mul (rep x n) x

theorem rep_eval (v : ℕ → S) (x : Term) (a : ℕ) :
    (rep x a).eval v = word (x.eval v) a := by
  induction a with
  | zero => rfl
  | succ k ih => rw [rep,eval,ih,word]

def transport (x y : Term) : Formula :=
  both (atom (mul x (var 1)) (mul (var 1) y))
       (atom (mul y (var 0)) (mul (var 0) x))

def simpleTest : Formula := bind (bind (transport (var 2) (var 3)))

def sandwich (x y : Term) : Formula :=
  both (transport x y)
    (both (atom (mul (mul (var 0) x) (var 1)) y)
          (atom (mul (mul (var 1) y) (var 0)) x))

def internalTest (n : ℕ) : Formula :=
  bind (bind (sandwich (rep (var 2) n) (rep (var 3) n)))

def naturalTest (n : ℕ) : Formula :=
  either (atom (rep (var 0) n) (rep (var 1) n)) (internalTest n)

def tests (f : ℕ → Formula) : List ℕ → Formula
  | [] => simpleTest
  | n :: ns => both (f n) (tests f ns)

noncomputable def innerBranch (A : Finset ℕ) : Formula := tests internalTest A.toList

def diagonal : Formula := atom (var 0) (var 1)

noncomputable def pairFormula (A : Finset ℕ) : Formula := either diagonal (innerBranch A)

noncomputable def allFormula (A : Finset ℕ) : Formula := tests naturalTest A.toList

theorem diagonal_pp : diagonal.PP := trivial

theorem branch_pp (A : Finset ℕ) : (innerBranch A).PP := by
  unfold innerBranch
  induction A.toList with
  | nil => exact ⟨trivial,trivial⟩
  | cons _ _ h => exact ⟨⟨⟨trivial,trivial⟩,trivial,trivial⟩,h⟩

theorem simpleTest_iff (v : ℕ → S) : simpleTest.Holds v ↔ Otto (v 0) (v 1) := Iff.rfl

theorem internalTest_iff (v : ℕ → S) (a : ℕ) :
    (internalTest a).Holds v ↔ Inner (word (v 0) a) (word (v 1) a) := by
  simp only [internalTest,sandwich,transport,Holds,rep_eval,eval,push,Inner,and_assoc]

theorem naturalTest_iff (v : ℕ → S) (a : ℕ) :
    (naturalTest a).Holds v ↔ Natural (word (v 0) a) (word (v 1) a) := by
  simp only [naturalTest,Holds,rep_eval,eval,internalTest_iff,Natural]

theorem tests_iff (v : ℕ → S) (f : ℕ → Formula) (l : List ℕ) :
    (tests f l).Holds v ↔ Otto (v 0) (v 1) ∧ ∀ a ∈ l, (f a).Holds v := by
  induction l with
  | nil => simp [tests,simpleTest_iff]
  | cons a l ih =>
    simp only [tests,Holds,ih,List.forall_mem_cons]
    exact and_left_comm

theorem two_definable (v : ℕ → S) (A : Finset ℕ) :
    (pairFormula A).Holds v ↔ TwoCase A (v 0) (v 1) := by
  simp only [pairFormula,diagonal,innerBranch,Holds,eval,tests_iff,Finset.mem_toList,
    internalTest_iff,TwoCase]

theorem powers_definable (v : ℕ → S) (A : Finset ℕ) :
    (allFormula A).Holds v ↔ Powers A (v 0) (v 1) := by
  simp only [allFormula,tests_iff,Finset.mem_toList,naturalTest_iff,Powers]

end PowerRelation
