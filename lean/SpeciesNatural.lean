import InnerCuts
import RegJ
import Mathlib.Algebra.Group.Prod
import Mathlib.Basic.Finite.Prod

/-!
# Two-sided conjugacy witnesses

In finite monoids, taking the same power at both ends of an intertwined
pair produces idempotents without changing the transported element.
-/

namespace NormalDiagram

open InnerCuts

variable {M : Type} [Monoid M]

/-- The four equations for natural conjugacy. -/
def Natural (a b : M) : Prop :=
  ∃ g h : M, a * g = g * b ∧ b * h = h * a ∧ h * a * g = b ∧ g * b * h = a

variable {a b c : M}

theorem natural_iff : Natural a b ↔ ∃ g h : M, unitAt (g*h) a ∧ h*a*g = b := by
  constructor
  · rintro ⟨g,h,ag,bh,out,k⟩
    exact ⟨g,h,⟨by rw [mul_assoc,← bh,← mul_assoc,k],by rw [← mul_assoc,ag,k]⟩,out⟩
  · rintro ⟨g,h,hp,rfl⟩
    refine ⟨g,h,?_,?_,rfl,(backwards g h a hp).2⟩
    · rw [← mul_assoc g (h*a) g,← mul_assoc g h a,hp.1]
    · rw [mul_assoc (h*a) g h,mul_assoc h a (g*h),hp.2]

theorem Natural.refl (a : M) : Natural a a :=
  ⟨1,1,by simp⟩

theorem Natural.symm (hab : Natural a b) : Natural b a := by
  obtain ⟨g,h,s,t,u,v⟩ := hab
  exact ⟨h,g,t,s,v,u⟩

theorem Natural.trans (hab : Natural a b) (hbc : Natural b c) : Natural a c := by
  obtain ⟨g,h,u,rfl⟩ := natural_iff.mp hab
  obtain ⟨f,k,v,rfl⟩ := natural_iff.mp hbc
  refine natural_iff.mpr ⟨g*f,k*h,?_,by simp only [mul_assoc]⟩
  have e : g*f*(k*h) = g*(f*k)*h := by simp only [mul_assoc]
  rw [e]
  exact slide g h (f*k) a u v

def naturalSetoid (M : Type) [Monoid M] : Setoid M :=
  ⟨Natural, Natural.refl, fun {_ _} => Natural.symm, fun {_ _ _} => Natural.trans⟩

private theorem fix_pow (s a : M) (h : unitAt s a) (k : ℕ) : unitAt (s^k) a := by
  induction k with
  | zero => simp [unitAt]
  | succ k ih =>
    constructor
    · rw [pow_succ,mul_assoc,h.1,ih.1]
    · rw [pow_succ,← mul_assoc,ih.2,h.2]

private theorem move_pow (g h : M) (k : ℕ) : (g*h)^k*g = g*(h*g)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (g*h)^(k+1)*g = (g*h)^k*g*(h*g) := by rw [pow_succ]; simp only [mul_assoc]
      _ = g*(h*g)^(k+1) := by rw [ih,pow_succ,mul_assoc]

theorem normalize_pair [Finite M] (hab : Natural a b) :
    ∃ g h : M, unitAt (g*h) a ∧ h*a*g = b ∧ (g*h)*(g*h) = g*h ∧ (h*g)*(h*g) = h*g := by
  obtain ⟨g,h,u,rfl⟩ := natural_iff.mp hab
  obtain ⟨k,hk,he⟩ := RegInner.hasIdempotentPowers_of_finite (M × M) (g*h,h*g)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  change ((g*h,h*g)^(m+1)) * ((g*h,h*g)^(m+1)) = (g*h,h*g)^(m+1) at he
  have e : g*(h*(g*h)^m) = (g*h)^(m+1) := by rw [← mul_assoc,pow_succ']
  have f : h*(g*h)^m*g = (h*g)^(m+1) := by rw [mul_assoc,move_pow,← mul_assoc,pow_succ']
  refine ⟨g,h*(g*h)^m,?_,?_,?_,?_⟩
  · rw [e]
    exact fix_pow _ _ u _
  · rw [mul_assoc h _ a,(fix_pow _ _ u m).1]
  · rw [e]
    exact congrArg Prod.fst he
  · rw [f]
    exact congrArg Prod.snd he

end NormalDiagram
