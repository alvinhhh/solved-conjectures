import Mathlib.GroupTheory.HNNExtension
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.List.Chain
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas

/-!
# Positive words inside a cyclic HNN extension

A positive subsemigroup means just a subsemigroup of a group avoiding 1.
We prove that for each x,y in it we can adjoin a positive solution to
g h = x and h g = y while preserving positivity. The proof uses Britton's
lemma on reduced words. In a reduced word we keep a possibly empty old
factor after a positive stable letter, and a nonempty old factor after a
negative stable letter.
-/

namespace PositiveExtension

open Subgroup HNNExtension Multiplicative

structure Cone (G : Type) [Group G] where
  live : G → Prop
  mul : ∀ {a b : G}, live a → live b → live (a*b)
  avoid_one : ¬ live 1

variable {G : Type} [Group G] {P : Cone G} {x y a b : G}

def Cone.soft (P : Cone G) (x : G) : Prop := x = 1 ∨ P.live x

theorem Cone.nontrivial (h : P.live x) : x ≠ 1 := by
  rintro rfl
  exact P.avoid_one h

theorem Cone.left (h : P.live x) (f : P.soft a) : P.live (x*a) := by
  rcases f with rfl|k
  · rwa [mul_one]
  exact P.mul h k

theorem Cone.right (h : P.live x) (f : P.soft a) : P.live (a*x) := by
  rcases f with rfl|k
  · rwa [one_mul]
  exact P.mul k h

theorem Cone.positive_power (h : P.live x) (n : ℕ) : P.live (x^(n+1)) := by
  induction n with
  | zero => rwa [pow_one]
  | succ n ih => rw [pow_succ]; exact P.mul ih h

theorem Cone.soft_power (h : P.live x) (n : ℕ) : P.soft (x^n) := by
  cases n with
  | zero => exact Or.inl (pow_zero _)
  | succ n => exact Or.inr (Cone.positive_power h n)

theorem Cone.infinite (h : P.live x) : ¬ IsOfFinOrder x := by
  apply orderOf_eq_zero_iff.mp
  apply orderOf_eq_zero_iff'.mpr
  rintro (_|n) e
  · exact (Nat.lt_irrefl _ e).elim
  exact Cone.nontrivial (Cone.positive_power h n)

theorem Cone.power (h : P.live x) (c : P.soft a) (d : a ∈ zpowers x) :
    ∃ n : ℕ, a = x^n := by
  obtain ⟨z,rfl⟩ := mem_zpowers_iff.mp d
  cases z with
  | ofNat n => exact ⟨n,zpow_natCast x n⟩
  | negSucc n =>
    have j := Cone.left (Cone.positive_power h n) c
    rw [zpow_negSucc,mul_inv_cancel] at j
    exact (P.avoid_one j).elim

noncomputable def cycle (h : P.live x) : Multiplicative ℤ ≃* zpowers x :=
  MonoidHom.ofInjective (f := zpowersHom G x) (by
    intro u v e
    exact Multiplicative.toAdd.injective
      (injective_zpow_iff_not_isOfFinOrder.mpr (Cone.infinite h) e))

noncomputable def switch (hx : P.live x) (hy : P.live y) :
    zpowers y ≃* zpowers x := (cycle hy).symm.trans (cycle hx)

theorem cycle_pow (h : P.live x) (n : ℕ) :
    ((cycle h (ofAdd (n : ℤ)) : zpowers x) : G) = x^n :=
  zpow_natCast x n

theorem switch_pow (hx : P.live x) (hy : P.live y)
    {a : zpowers y} {n : ℕ} (e : (a : G) = y^n) :
    (switch hx hy a : G) = x^n := by
  have u : a = cycle hy (ofAdd (n : ℤ)) := Subtype.ext (e.trans (cycle_pow hy n).symm)
  rw [u,switch,MulEquiv.trans_apply,MulEquiv.symm_apply_apply,cycle_pow]

theorem switch_soft (hx : P.live x) (hy : P.live y)
    (a : zpowers y) (h : P.soft a) : P.soft (switch hx hy a : G) := by
  obtain ⟨n,hn⟩ := Cone.power hy h a.property
  rw [switch_pow hx hy hn]
  exact Cone.soft_power hx n

theorem switch_live (hx : P.live x) (hy : P.live y)
    (a : zpowers x) (h : P.live a) : P.live ((switch hx hy).symm a : G) := by
  change P.live (switch hy hx a : G)
  obtain ⟨n,hn⟩ := Cone.power hx (Or.inr h) a.property
  rw [switch_pow hy hx hn]
  cases n with
  | zero => exact (Cone.nontrivial h (hn.trans (pow_zero _))).elim
  | succ n => exact Cone.positive_power hy n

section reduced

variable {A B : Subgroup G} (φ : A ≃* B)

abbrev Signed (G : Type) := ℤˣ × G

def GoodLetter (P : Cone G) (u : Signed G) : Prop :=
  (u.1 = 1 ∧ P.soft u.2) ∨ (u.1 = -1 ∧ P.live u.2)

def Reduced (A B : Subgroup G) (l : List (Signed G)) : Prop :=
  l.IsChain (fun a b => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1)

def tail (l : List (Signed G)) : HNNExtension G A B φ :=
  (l.map fun u => t ^ (u.1 : ℤ) * of u.2).prod

def Admissible (P : Cone G) (w : HNNExtension G A B φ) : Prop :=
  ∃ a l, P.soft a ∧ (∀ u ∈ l, GoodLetter P u) ∧ Reduced A B l ∧
    w = of a * tail φ l

def Acts (P : Cone G) (z : HNNExtension G A B φ) : Prop :=
  ∀ w, Admissible φ P w → Admissible φ P (z*w) ∧ z*w ≠ 1

theorem tail_nil : tail φ [] = 1 := rfl

theorem tail_in (a : G) (l : List (Signed G)) :
    tail φ ((1,a)::l) = t*of a*tail φ l := by
  simp [tail]

theorem tail_out (a : G) (l : List (Signed G)) :
    tail φ ((-1,a)::l) = t⁻¹*of a*tail φ l := by
  simp [tail]

theorem admissible_one (P : Cone G) : Admissible φ P 1 :=
  ⟨1,[],Or.inl rfl,by simp,List.isChain_nil,by rw [map_one,tail_nil,one_mul]⟩

theorem reduced_ne (a : G) (l : List (Signed G)) (d : Reduced A B l)
    (n : l = [] → a ≠ 1) : (of a * tail φ l : HNNExtension G A B φ) ≠ 1 := by
  intro k
  let r : NormalWord.ReducedWord G A B := ⟨a,l,d⟩
  have w : r.prod φ ∈ (of.range : Subgroup (HNNExtension G A B φ)) := by
    exact ⟨1,by rw [map_one]; exact k.symm⟩
  have u : l = [] := ReducedWord.toList_eq_nil_of_mem_of_range φ r w
  rw [u,tail_nil,mul_one] at k
  exact n u (of_injective φ (k.trans (map_one of).symm))

theorem live_head {l : List (Signed G)} (c : P.live a) (q : ∀ u ∈ l, GoodLetter P u)
    (d : Reduced A B l) :
    Admissible φ P (of a * tail φ l) ∧ (of a * tail φ l : HNNExtension G A B φ) ≠ 1 :=
  ⟨⟨a,l,Or.inr c,q,d,rfl⟩,reduced_ne φ a l d (fun _ => Cone.nontrivial c)⟩

theorem live_cons {u : Signed G} {l : List (Signed G)} (c : GoodLetter P u)
    (q : ∀ v ∈ l, GoodLetter P v) (d : Reduced A B (u::l)) :
    Admissible φ P (tail φ (u::l)) ∧ tail φ (u::l) ≠ 1 := by
  have r := reduced_ne φ 1 (u::l) d (by simp)
  rw [map_one,one_mul] at r
  refine ⟨⟨1,u::l,Or.inl rfl,?_,d,by rw [map_one,one_mul]⟩,r⟩
  intro v e
  rcases List.mem_cons.mp e with rfl|h
  · exact c
  exact q _ h

theorem old_acts (h : P.live x) : Acts φ P (of x) := by
  rintro _ ⟨a,l,s,q,d,rfl⟩
  rw [← mul_assoc,← map_mul]
  exact live_head φ (Cone.left h s) q d

def enlarged (P : Cone G) : Cone (HNNExtension G A B φ) where
  live := Acts φ P
  mul := by
    intro a b m n w h
    rw [mul_assoc]
    exact m _ (n w h).1
  avoid_one := by
    intro h
    exact (h _ (admissible_one φ P)).2 (one_mul _)

end reduced

section pinch

variable (hx : P.live x) (hy : P.live y)

local notation "E" => HNNExtension G (zpowers y) (zpowers x) (switch hx hy)

theorem forward : (enlarged (switch hx hy) P).live t := by
  rintro _ ⟨a,l,s,q,d,rfl⟩
  rw [← mul_assoc,← tail_in]
  by_cases ok : Reduced (zpowers y) (zpowers x) ((1,a)::l)
  · exact live_cons _ (Or.inl ⟨rfl,s⟩) q ok
  cases l with
  | nil => exact (ok (List.IsChain.singleton _)).elim
  | cons v l =>
    have h : a ∈ zpowers y ∧ (1 : ℤˣ) ≠ v.1 := by
      by_contra e
      apply ok
      exact List.isChain_cons_cons.mpr ⟨fun t => Classical.byContradiction
        fun n => e ⟨t,n⟩,d⟩
    rcases q v List.mem_cons_self with m|m
    · exact (h.2 m.1.symm).elim
    obtain ⟨u,b⟩ := v
    obtain ⟨r,live⟩ := m
    change u = -1 at r
    subst u
    let c : zpowers y := ⟨a,h.1⟩
    have eq : (t * of a * t⁻¹ : E) = of (switch hx hy c : G) :=
      (equiv_eq_conj c).symm
    rw [tail_in,tail_out,← mul_assoc,← mul_assoc,eq,← map_mul]
    exact live_head _ (Cone.right live (switch_soft hx hy c s))
      (fun z hz => q z (List.mem_cons_of_mem _ hz)) (List.IsChain.tail d)

theorem backward {z : G} (v : P.live z) :
    (enlarged (switch hx hy) P).live (t⁻¹ * of z) := by
  rintro _ ⟨a,l,s,q,d,rfl⟩
  have u := Cone.left v s
  rw [mul_assoc,← mul_assoc (of z),← map_mul,← mul_assoc,← tail_out]
  by_cases ok : Reduced (zpowers y) (zpowers x) ((-1,z*a)::l)
  · exact live_cons _ (Or.inr ⟨rfl,u⟩) q ok
  cases l with
  | nil => exact (ok (List.IsChain.singleton _)).elim
  | cons w l =>
    have h : z*a ∈ zpowers x ∧ (-1 : ℤˣ) ≠ w.1 := by
      by_contra e
      apply ok
      apply List.isChain_cons_cons.mpr
      refine ⟨fun t => Classical.byContradiction fun n => e ⟨?_,n⟩,d⟩
      simpa only [toSubgroup_neg_one] using t
    rcases q w List.mem_cons_self with m|m
    · obtain ⟨i,b⟩ := w
      obtain ⟨r,soft⟩ := m
      change i = 1 at r
      subst i
      let c : zpowers x := ⟨z*a,h.1⟩
      have eq : (t⁻¹ * of (z*a) * t : E) = of ((switch hx hy).symm c : G) :=
        (equiv_symm_eq_conj c).symm
      rw [tail_out,tail_in,← mul_assoc,← mul_assoc,eq,← map_mul]
      exact live_head _ (Cone.left (switch_live hx hy c u) soft)
        (fun e he => q e (List.mem_cons_of_mem _ he)) (List.IsChain.tail d)
    exact (h.2 m.1.symm).elim

include hx hy in
theorem adjoin :
    ∃ (H : Type) (_ : Group H) (Q : Cone H) (f : G →* H) (g h : H),
      Function.Injective f ∧ (∀ z, P.live z → Q.live (f z)) ∧
      Q.live g ∧ Q.live h ∧ g*h = f x ∧ h*g = f y := by
  let c : zpowers y := ⟨y,mem_zpowers y⟩
  have e : (switch hx hy c : G) = x :=
    (switch_pow hx hy (n := 1) (a := c) (pow_one y).symm).trans (pow_one x)
  refine ⟨HNNExtension G (zpowers y) (zpowers x) (switch hx hy),inferInstance,enlarged (switch hx hy) P,of,t,t⁻¹*of x,
    of_injective (switch hx hy),fun _ p => old_acts _ p,forward hx hy,backward hx hy hx,?_,?_⟩
  · rw [mul_inv_cancel_left]
  · have d : (of x : E) = t * of y * t⁻¹ := by
      simpa only [e] using (equiv_eq_conj (φ := switch hx hy) c)
    rw [d,← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul,inv_mul_cancel_right]

end pinch

end PositiveExtension
