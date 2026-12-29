import ExtremeNatural
import Mathlib.Algebra.Group.WithOne.Defs
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Option
import Mathlib.Order.Preorder.Finite

/-!
# A finite formula for an entire natural conjugacy class

Choose a minimal supporting idempotent once for the input. The pairs
in the class formula are splittings of that single idempotent. There
is no regularity assumption on the input or on the semigroup.
-/

namespace ExtremeNatural

variable {T : Type} [Monoid T] {x y p q e g h : T}

structure Support (e x : T) : Prop where
  idem : e*e = e
  fix : Fixes e x
  least : ∀ f, f*f = f → Fixes f x → Fixes e f → f = e

def Split (e p q : T) : Prop := e*p = p ∧ q*e = q ∧ p*q = e

theorem Fixes.mul (a : Fixes g x) (b : Fixes h x) : Fixes (g*h) x :=
  ⟨by rw [mul_assoc,b.1,a.1],by rw [← mul_assoc,a.2,b.2]⟩

theorem Fixes.trans (a : Fixes e g) (b : Fixes g x) : Fixes e x := by
  constructor
  · calc
      e*x = e*(g*x) := congrArg (e*·) b.1.symm
      _ = x := by rw [← mul_assoc,a.1,b.1]
  calc
    x*e = x*g*e := congrArg (·*e) b.2.symm
    _ = x := by rw [mul_assoc,a.2,b.2]

theorem Fixes.pow (a : Fixes g x) (n : ℕ) : Fixes (g^n) x := by
  induction n with
  | zero => rw [pow_zero]; exact ⟨one_mul _,mul_one _⟩
  | succ n ih => rw [pow_succ]; exact ih.mul a

theorem Fixes.posPow (a : Fixes e g) (n : ℕ) : Fixes e (g^(n+1)) := by
  induction n with
  | zero => rw [pow_one]; exact a
  | succ n ih =>
    rw [pow_succ _ (n+1)]
    exact ⟨by rw [← mul_assoc,ih.1],by rw [mul_assoc,a.2]⟩

theorem support_exists [Finite T] (x : T) : ∃ e, Support e x := by
  let s : Set T := {e | e*e = e ∧ Fixes e x}
  let below : T → Set T := fun e => {f | Fixes e f}
  have ne : s.Nonempty := ⟨1,one_mul _,one_mul _,mul_one _⟩
  obtain ⟨e,⟨ee,ex⟩,m⟩ := Set.Finite.exists_minimalFor below s (Set.toFinite _) ne
  refine ⟨e,ee,ex,?_⟩
  intro f ff fx ef
  have sub : below f ≤ below e := fun _ r => ef.trans r
  have fe : Fixes f e := m ⟨ff,fx⟩ sub (show e ∈ below e from ⟨ee,ee⟩)
  exact ef.1.symm.trans fe.2

theorem positive_idem [Finite T] (s : T) : ∃ n : ℕ, 0 < n ∧ s^n*s^n = s^n := by
  obtain ⟨i, j, hij, heq⟩ : ∃ i j : ℕ, i < j ∧ s ^ i = s ^ j := by
    obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => s ^ k)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i, j, h, heq⟩
    · exact ⟨j, i, h, heq.symm⟩
  let d := j - i
  have hd : 0 < d := Nat.sub_pos_of_lt hij
  have hi : s ^ d * s ^ i = s ^ i := by
    unfold d
    rw [← pow_add, Nat.sub_add_cancel hij.le, ← heq]
  let k := d * (i + 1)
  have hik : i ≤ k := (Nat.le_succ i).trans (Nat.le_mul_of_pos_left _ hd)
  have hk : s ^ d * s ^ k = s ^ k := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hik
    rw [hr, pow_add, ← mul_assoc, hi]
  have hpow (r : ℕ) : (s ^ d) ^ r * s ^ k = s ^ k := by
    induction r with
    | zero => rw [pow_zero, one_mul]
    | succ r ih => rw [pow_succ, mul_assoc, hk, ih]
  refine ⟨k, Nat.mul_pos hd (Nat.succ_pos i), ?_⟩
  have h := hpow (i + 1)
  rw [← pow_mul] at h
  exact h

theorem Support.period [Finite T] (d : Support e x) (f : Fixes g x) (u : Fixes e g) :
    ∃ n : ℕ, g^(n+1) = e := by
  obtain ⟨_|n,k,i⟩ := positive_idem g
  · exact False.elim (Nat.lt_irrefl _ k)
  exact ⟨n,d.least _ i (f.pow _) (u.posPow n)⟩

theorem Support.compress [Finite T] (d : Support e x) (l : Link x y g h) :
    ∃ p q, Split e p q ∧ q*x*p = y := by
  let w := e*(g*h)*e
  have u : Fixes e w := ⟨by unfold w; rw [← mul_assoc,← mul_assoc,d.idem],
    by unfold w; rw [mul_assoc (e*(g*h)),d.idem]⟩
  have f : Fixes w x := (d.fix.mul l.fixes).mul d.fix
  obtain ⟨n,r⟩ := d.period f u
  have s : Fixes e (w^n*e) := by
    refine ⟨?_,by rw [mul_assoc,d.idem]⟩
    cases n with
    | zero => rw [pow_zero,one_mul,d.idem]
    | succ n => rw [← mul_assoc,(u.posPow n).1]
  refine ⟨w^n*e*g,h*e,⟨by rw [← mul_assoc,s.1],by rw [mul_assoc,d.idem],?_⟩,?_⟩
  · calc
      w^n*e*g*(h*e) = w^n*w := by unfold w; simp only [mul_assoc]
      _ = e := by rw [← pow_succ,r]
  have a : Fixes (w^n*e) x := (f.pow n).mul d.fix
  rw [mul_assoc h e x,d.fix.1,← mul_assoc,mul_assoc h x (w^n*e),a.2,l.toY]

theorem class_formula [Finite T] (d : Support e x) (y : T) :
    Natural x y ↔ ∃ p q, Split e p q ∧ q*x*p = y := by
  constructor
  · rintro (rfl|⟨g,h,l⟩)
    · exact ⟨e,e,⟨d.idem,d.idem,d.idem⟩,by rw [d.fix.1,d.fix.2]⟩
    exact d.compress l
  rintro ⟨p,q,k,rfl⟩
  exact Or.inr ⟨p,q,rotate (by rw [k.2.2]; exact d.fix)⟩

variable {S : Type} [Semigroup S]

theorem natural_adjoin (x y : S) : Natural (x : WithOne S) (y : WithOne S) ↔ Natural x y := by
  constructor
  · rintro (d|⟨a,b,l⟩)
    · exact Or.inl (WithOne.coe_injective d)
    cases a with
    | one => exact Or.inl (WithOne.coe_injective (by simpa only [mul_one,one_mul] using l.right))
    | coe a =>
      cases b with
      | one =>
        exact Or.inl (WithOne.coe_injective (by simpa only [mul_one,one_mul] using l.left.symm))
      | coe b =>
        exact Or.inr ⟨a,b,WithOne.coe_injective l.right,WithOne.coe_injective l.left,
          WithOne.coe_injective l.toY,WithOne.coe_injective l.toX⟩
  rintro (rfl|⟨a,b,l⟩)
  · exact Or.inl rfl
  exact Or.inr ⟨a,b,WithOne.coe_inj.mpr l.right,WithOne.coe_inj.mpr l.left,
    WithOne.coe_inj.mpr l.toY,WithOne.coe_inj.mpr l.toX⟩

theorem finite_class [Finite S] (x : S) :
    ∃ e : WithOne S, Support e (x : WithOne S) ∧ ∀ y : S, Natural x y ↔
      ∃ p q, Split e p q ∧ q*(x : WithOne S)*p = (y : WithOne S) := by
  have : Finite (WithOne S) := inferInstanceAs (Finite (Option S))
  obtain ⟨e,d⟩ := support_exists (x : WithOne S)
  exact ⟨e,d,fun y => (natural_adjoin x y).symm.trans (class_formula d _)⟩

end ExtremeNatural
