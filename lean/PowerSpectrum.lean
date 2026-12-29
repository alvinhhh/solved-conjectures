import PowerConcept
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Choose
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Order.Monotone.Basic

/-!
# A finite group of translations and even coordinate flips

Each site has two slots. Ordinary sites are indexed by I. At the extra
site the flip is forced to be the sum of the other flips modulo two.
-/

namespace PowerRelation

variable {I : Type} [Fintype I]

def shade (s : I → ZMod 2) : Option I → ZMod 2
  | none => ∑ i, s i
  | some i => s i

theorem shade_add (s t : I → ZMod 2) (i : Option I) :
    shade (s+t) i = shade s i + shade t i := by
  cases i with
  | none => simp [shade,Finset.sum_add_distrib]
  | some => rfl

theorem shade_zero (i : Option I) : shade 0 i = 0 := by
  cases i <;> simp [shade]

abbrev Bank (m : Option I → ℕ) :=
  (i : Option I) → ZMod 2 → ZMod (m i + 1)

structure Shell (m : Option I → ℕ) where
  data : Bank m
  flip : I → ZMod 2

variable {m : Option I → ℕ}

omit [Fintype I] in
theorem shell_ext {u v : Shell m} (h : u.data = v.data) (k : u.flip = v.flip) : u = v := by
  cases u
  cases v
  exact congr (congrArg _ h) k

instance shellFinite (m : Option I → ℕ) : Finite (Shell m) :=
  Finite.of_injective (fun x => (x.data,x.flip)) fun _ _ e =>
    shell_ext (congrArg Prod.fst e) (congrArg Prod.snd e)

instance shellGroup (m : Option I → ℕ) : Group (Shell m) where
  one := ⟨fun _ _ => 0,0⟩
  mul x y := ⟨fun i c => x.data i c + y.data i (c + shade x.flip i),x.flip + y.flip⟩
  inv x := ⟨fun i c => -x.data i (c + shade (-x.flip) i),-x.flip⟩
  one_mul x := by
    apply shell_ext
    · funext i c
      change 0 + x.data i (c + shade 0 i) = x.data i c
      rw [shade_zero,add_zero,zero_add]
    · exact zero_add _
  mul_one x := by
    apply shell_ext
    · funext i c
      exact add_zero _
    · exact add_zero _
  mul_assoc x y z := by
    apply shell_ext
    · funext i c
      change (x.data i c + y.data i (c + shade x.flip i)) +
        z.data i (c + shade (x.flip+y.flip) i) =
        x.data i c + (y.data i (c + shade x.flip i) +
        z.data i ((c + shade x.flip i) + shade y.flip i))
      rw [shade_add,add_assoc,add_assoc c]
    · exact add_assoc _ _ _
  inv_mul_cancel x := by
    apply shell_ext
    · funext i c
      exact neg_add_cancel _
    · exact neg_add_cancel _

theorem shell_mul (x y : Shell m) (i : Option I) (c : ZMod 2) :
    (x*y).data i c = x.data i c + y.data i (c + shade x.flip i) := rfl

theorem shell_flip (x y : Shell m) : (x*y).flip = x.flip + y.flip := rfl

def translation (p : Bank m) : Shell m := ⟨p,0⟩

theorem translation_pow (p : Bank m) (d : ℕ) :
    translation p ^ d = translation (m := m) (fun i c => (d : ZMod (m i + 1)) * p i c) := by
  induction d with
  | zero =>
    rw [pow_zero]
    apply shell_ext
    · funext i c
      change (0 : ZMod (m i + 1)) = ↑(0 : ℕ) * p i c
      simp
    · rfl
  | succ d ih =>
    rw [pow_succ,ih]
    apply shell_ext
    · funext i c
      rw [shell_mul]
      simp only [translation,shade_zero,add_zero,Nat.cast_succ,add_mul,one_mul]
    · exact zero_add _

theorem translation_conj (p q : Bank m) :
    Conjugate (translation p) (translation q) ↔
      ∃ s : I → ZMod 2, ∀ i c, p i c = q i (c + shade s i) := by
  constructor
  · rintro ⟨g,h⟩
    refine ⟨g.flip,fun i c => ?_⟩
    have t := congrArg (fun z : Shell m => z.data i c) h
    change p i c + g.data i (c+shade 0 i) = g.data i c + q i (c+shade g.flip i) at t
    rw [shade_zero,add_zero,add_comm (g.data i c)] at t
    exact add_right_cancel t
  rintro ⟨s,h⟩
  refine ⟨⟨fun _ _ => 0,s⟩,shell_ext ?_ ?_⟩
  · funext i c
    change p i c + 0 = 0 + q i (c + shade s i)
    rw [add_zero,zero_add,h]
  · exact (zero_add s).trans (add_zero s).symm

/-- The translations commute, and every commutator is a translation. -/
theorem shell_metabelian (x y z t : Shell m) :
    (x*y*x⁻¹*y⁻¹)*(z*t*z⁻¹*t⁻¹) = (z*t*z⁻¹*t⁻¹)*(x*y*x⁻¹*y⁻¹) := by
  have f (a b : Shell m) : (a*b*a⁻¹*b⁻¹).flip = 0 := by
    change a.flip + b.flip + -a.flip + -b.flip = 0
    rw [add_comm a.flip,add_assoc b.flip,add_neg_cancel,add_zero,add_neg_cancel]
  apply shell_ext
  · funext i c
    rw [shell_mul,shell_mul (z*t*z⁻¹*t⁻¹),f,f,shade_zero,add_zero]
    exact add_comm _ _
  · exact add_comm (x*y*x⁻¹*y⁻¹).flip (z*t*z⁻¹*t⁻¹).flip

end PowerRelation

/-!
# Which powers are conjugate?

Give each divisor its own site and allow an additional modulus at the
parity site. At precisely the multiples of one of the chosen moduli a
nontrivial flip becomes invisible, freeing the parity adjustment.
-/

namespace PowerRelation

variable {I : Type} [Fintype I] {m : Option I → ℕ}

def aim : Option I → ZMod 2
  | none => 1
  | some _ => 0

def marker (m : Option I → ℕ) (r : Option I → ZMod 2) : Shell m :=
  translation (m := m) (fun i c => if c = r i then 1 else 0)

theorem marker_test (m : Option I → ℕ) (d : ℕ) :
    Conjugate ((marker m 0)^d) ((marker m aim)^d) ↔
    ∃ s, ∀ i : Option I, m i + 1 ∣ d ∨ shade s i = aim i := by
  unfold marker
  rw [translation_pow,translation_pow,translation_conj]
  constructor
  · rintro ⟨s,h⟩
    refine ⟨s,fun i => or_iff_not_imp_left.mpr (fun n => ?_)⟩
    by_contra hn
    have z := h i 0
    simp only [Pi.zero_apply,zero_add,ite_true,ite_eq_right hn,mul_one,mul_zero] at z
    exact n ((ZMod.natCast_eq_zero_iff _ _).mp z)
  rintro ⟨s,h⟩
  refine ⟨s,fun i c => ?_⟩
  rcases h i with v|v
  · rw [(ZMod.natCast_eq_zero_iff _ _).mpr v,zero_mul,zero_mul]
  · simp only [v,Pi.zero_apply,add_eq_right]

theorem parity_spectrum (m : Option I → ℕ) (d : ℕ) :
    Conjugate ((marker m 0)^d) ((marker m aim)^d) ↔ ∃ i, m i + 1 ∣ d := by
  classical
  rw [marker_test]
  constructor
  · rintro ⟨s,h⟩
    by_contra n
    have k (i) : shade s i = aim i := (h i).resolve_left (fun v => n ⟨i,v⟩)
    have z : s = 0 := funext (fun i => k (some i))
    have t := k none
    rw [z,shade_zero] at t
    exact zero_ne_one t
  rintro ⟨_|j,h⟩
  · refine ⟨0,?_⟩
    rintro (_|i)
    · exact Or.inl h
    · exact Or.inr rfl
  · let s : I → ZMod 2 := fun i => if j = i then 1 else 0
    refine ⟨s,?_⟩
    rintro (_|i)
    · right
      exact Fintype.sum_ite_eq j (fun _ => (1 : ZMod 2))
    · by_cases e : j = i
      · subst i
        exact Or.inl h
      exact Or.inr (ite_eq_right e)

def moduli (A : Finset ℕ) (b : ℕ) : Option (↥A) → ℕ
  | none => b+1
  | some i => i.val

theorem separate_moduli (A : Finset ℕ) (b : ℕ) (h : ¬ ∃ a ∈ A, a+1 ∣ b+1) :
    ∃ x y : Shell (moduli A b), (∀ a ∈ A, Conjugate (x^(a+1)) (y^(a+1))) ∧
      ¬ Conjugate (x^(b+1)) (y^(b+1)) := by
  refine ⟨marker _ 0,marker _ aim,fun a ha => (parity_spectrum _ _).mpr ?_,?_⟩
  · exact ⟨some ⟨a,ha⟩,dvd_refl _⟩
  intro e
  obtain ⟨_|i,d⟩ := (parity_spectrum _ _).mp e
  · have v := Nat.le_of_dvd (Nat.succ_pos _) d
    change b+1+1 ≤ b+1 at v
    omega
  exact h ⟨i.val,i.property,d⟩

end PowerRelation

/-!
# Exact implication order and a first-order antichain

The same modulo-divisibility test is necessary on finite metabelian
groups with an adjoined zero and sufficient on all semigroups.
-/

namespace PowerRelation

def Metabelian (G : Type) [Group G] : Prop :=
  ∀ x y z t : G, (x*y*x⁻¹*y⁻¹)*(z*t*z⁻¹*t⁻¹) = (z*t*z⁻¹*t⁻¹)*(x*y*x⁻¹*y⁻¹)

def RefinesOnUnits (A B : Finset ℕ) : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Metabelian G → ∀ x y : G,
    TwoCase A (x : WithZero G) (y : WithZero G) → Powers B (x : WithZero G) (y : WithZero G)

theorem on_units (A B : Finset ℕ) : RefinesOnUnits A B ↔ Covers A B := by
  constructor
  · intro e b hb
    by_contra h
    obtain ⟨x,y,a,d⟩ := separate_moduli A b h
    have t := e _ shell_metabelian x y ((unit_two _ _ _).mpr a)
    exact d ((unit_powers B x y).mp t b hb)
  intro h G _ _ _ x y u
  exact powers_mono h (two_le_powers u)

theorem two_order (A B : Finset ℕ) :
    (∀ (S : Type) [Semigroup S] (x y : S), TwoCase A x y → TwoCase B x y) ↔
      Covers A B := by
  refine ⟨fun h => (on_units A B).mp ?_,fun c _ _ _ _ => two_mono c⟩
  intro G _ _ _ x y u
  exact two_le_powers (h _ _ _ u)

theorem powers_order (A B : Finset ℕ) :
    (∀ (S : Type) [Semigroup S] (x y : S), Powers A x y → Powers B x y) ↔
      Covers A B := by
  refine ⟨fun h => (on_units A B).mp ?_,fun c _ _ _ _ => powers_mono c⟩
  intro G _ _ _ x y u
  exact h _ _ _ (two_le_powers u)

def Formula.rel (p : Formula) {S : Type} [Semigroup S] (x y : S) : Prop :=
  p.Holds (fun i => if i = 0 then x else y)

def Notion (p : Formula) : Prop :=
  (∀ (S : Type) [Semigroup S] (v : ℕ → S), p.Holds v ↔ p.rel (v 0) (v 1)) ∧
  (∀ (S : Type) [Semigroup S], Equivalence (p.rel (S := S))) ∧
  (∀ (G : Type) [Group G] (x y : G), p.rel x y ↔ Conjugate x y)

def Refines (p q : Formula) : Prop :=
  ∀ (S : Type) [Semigroup S] (x y : S), p.rel x y → q.rel x y

theorem pair_rel {S : Type} [Semigroup S] (A : Finset ℕ) (x y : S) :
    (pairFormula A).rel x y ↔ TwoCase A x y := two_definable _ A

theorem pair_notion (A : Finset ℕ) : Notion (pairFormula A) := by
  refine ⟨fun _ _ v => (two_definable v A).trans (pair_rel A _ _).symm,?_,?_⟩
  · intro S s
    have e : (pairFormula A).rel (S := S) = TwoCase (S := S) A :=
      funext (fun x => funext (fun y => propext (pair_rel A x y)))
    rw [e]
    exact two_equiv A S
  · intro G _ x y
    exact (pair_rel A x y).trans (two_group A x y)

theorem pair_order (A B : Finset ℕ) :
    Refines (pairFormula A) (pairFormula B) ↔ Covers A B := by
  rw [← two_order]
  simp only [Refines,pair_rel]

theorem increasing_primes : ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ n, (f n).Prime := by
  choose g h using Nat.exists_infinite_primes
  let f : ℕ → ℕ := Nat.rec (g 2) (fun _ p => g (p+1))
  refine ⟨f,strictMono_nat_of_lt_succ (fun n => (h (f n + 1)).1),?_⟩
  rintro (_|n)
  · exact (h 2).2
  · exact (h (f n + 1)).2

theorem prime_order {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    Refines (pairFormula {p-1}) (pairFormula {q-1}) ↔ p = q := by
  rw [pair_order]
  simp [Covers,Nat.sub_add_cancel hp.pos,Nat.sub_add_cancel hq.pos,
    Nat.prime_dvd_prime_iff_eq hp hq]

/-- Problem 7.16. Each formula consists of two primitive positive cases. -/
theorem first_order_antichain :
    ∃ f : ℕ → Formula, (∀ n, Notion (f n)) ∧
      (∀ n, ∃ a b : Formula, a.PP ∧ b.PP ∧ f n = .either a b) ∧
      ∀ i j, Refines (f i) (f j) ↔ i = j := by
  obtain ⟨p,h,k⟩ := increasing_primes
  refine ⟨fun n => pairFormula {p n-1},fun _ => pair_notion _,
    fun n => ⟨diagonal,innerBranch {p n-1},diagonal_pp,branch_pp _,rfl⟩,fun i j => ?_⟩
  exact (prime_order (k i) (k j)).trans h.injective.eq_iff

end PowerRelation
