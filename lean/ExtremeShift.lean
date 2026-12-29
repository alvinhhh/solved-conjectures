import Mathlib.Algebra.Group.Basic

/-!
# Universal shift equivalence when an idempotent exists

The exponent of p x n is n+1, so no identity is needed.
The diagonal covers all uses of an adjoined identity as a witness.
-/

namespace ExtremeShift

variable {S : Type} [Semigroup S]

def p (x : S) : ℕ → S
  | 0 => x
  | n+1 => p x n * x

def Idem (x : S) : Prop := x*x = x

def Shift (x y : S) : Prop :=
  x = y ∨ ∃ (n : ℕ) (g h : S), x*g = g*y ∧ y*h = h*x ∧
    g*h = p x n ∧ h*g = p y n

def NilOverBand (S : Type) [Semigroup S] : Prop :=
  (∀ x : S, ∃ n, Idem (p x n)) ∧
  (∀ e s : S, Idem e → Idem (e*s) ∧ Idem (s*e)) ∧
  (∀ e f : S, Idem e → Idem f → e*f*e = e)

variable {e f x y a b : S}

theorem add_word (x : S) (n m : ℕ) : p x (n+m+1) = p x n * p x m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc,p,ih,mul_assoc,p]

theorem word_left (h : a*x = x) (n : ℕ) : a*p x n = p x n := by
  induction n with
  | zero => exact h
  | succ n ih => rw [p,← mul_assoc,ih]

theorem word_right (h : x*a = x) (n : ℕ) : p x n*a = p x n := by
  induction n with
  | zero => exact h
  | succ n _ => rw [p,mul_assoc,h]

theorem idem_word (h : Idem e) (n : ℕ) : p e n = e := by
  induction n with
  | zero => rfl
  | succ n ih => rw [p,ih,h]

theorem commute_word (x : S) (n : ℕ) : x*p x n = p x n*x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [p,← mul_assoc,ih]

theorem stationary (i : Idem e) (c : Shift x e) : ∃ n, p x n*x = p x n := by
  rcases c with rfl|⟨n,g,h,k,_,w,_⟩
  · exact ⟨0,i⟩
  refine ⟨n+1,?_⟩
  have v : p x (n+1) = g*e*h := by
    rw [p,← commute_word,← w,← mul_assoc,k]
  rw [← commute_word,v,← mul_assoc,← mul_assoc,k,mul_assoc g e e,i]

theorem stable_idem {n : ℕ} (s : p x n*x = p x n) : Idem (p x n) := by
  have h (m : ℕ) : p x n*p x m = p x n := by
    induction m with
    | zero => exact s
    | succ m ih => rw [p,← mul_assoc,ih,s]
  exact h n

theorem right_inverse (r : a*b = e) (h : a*e = a) {n : ℕ}
    (s : p a n*a = p a n) : a = e := by
  induction n with
  | zero =>
    change a*a = a at s
    calc
      a = a*(a*b) := by rw [r,h]
      _ = e := by rw [← mul_assoc,s,r]
  | succ n ih =>
    apply ih
    have k := congrArg (·*b) s
    rw [mul_assoc (p a (n+1)),r,word_right h,p,mul_assoc (p a n),r,word_right h] at k
    exact k

theorem comparable (c : ∀ x y : S, Shift x y)
    (i : Idem e) (j : Idem f) (u : e*f = f) (v : f*e = f) : e = f := by
  rcases c e f with d|⟨n,g,h,_,_,r,t⟩
  · exact d
  rw [idem_word i] at r
  rw [idem_word j] at t
  let a := e*g*f
  let b := f*h*e
  have m : a*b = e := by
    change e*g*f*(f*h*e) = e
    calc
      _ = e*g*(f*f)*h*e := by simp only [mul_assoc]
      _ = e*(g*(h*g)*h)*e := by rw [j,← t]; simp only [mul_assoc]
      _ = e := by rw [← mul_assoc g,r,mul_assoc e g h,r,i,i,i]
  have m' : b*a = f := by
    change f*h*e*(e*g*f) = f
    calc
      _ = f*h*(e*e)*g*f := by simp only [mul_assoc]
      _ = f*(h*(g*h)*g)*f := by rw [i,← r]; simp only [mul_assoc]
      _ = f := by rw [← mul_assoc h,t,mul_assoc f h g,t,j,j,j]
  have a1 : a*e = a := by change e*g*f*e = e*g*f; rw [mul_assoc,v]
  have b1 : b*e = b := by change f*h*e*e = f*h*e; rw [mul_assoc,i]
  have b2 : e*b = b := by change e*(f*h*e) = f*h*e; rw [← mul_assoc,← mul_assoc,u]
  obtain ⟨l,sl⟩ := stationary i (c a e)
  have eq := right_inverse m a1 sl
  rw [eq,b2] at m
  rw [eq,b1] at m'
  exact m.symm.trans m'

theorem sandwich (c : ∀ x y : S, Shift x y) (i : Idem e) (x : S) : e*x*e = e := by
  let a := e*x*e
  have l : e*a = a := by change e*(e*x*e) = e*x*e; rw [← mul_assoc,← mul_assoc,i]
  have r : a*e = a := by change e*x*e*e = e*x*e; rw [mul_assoc,i]
  obtain ⟨n,s⟩ := stationary i (c a e)
  have h := comparable c i (stable_idem s) (word_left l n) (word_right r n)
  rw [← h,l] at s
  exact s

theorem universal_nil (c : ∀ x y : S, Shift x y) (i : Idem e) : NilOverBand S := by
  refine ⟨?_,?_,fun a b h _ => sandwich c h b⟩
  · intro x
    obtain ⟨n,s⟩ := stationary i (c x e)
    exact ⟨n,stable_idem s⟩
  intro a x h
  have k := sandwich c h x
  exact ⟨by unfold Idem; rw [← mul_assoc,k],
    by unfold Idem; rw [mul_assoc,← mul_assoc a,k]⟩

theorem stay (t : NilOverBand S) (i : Idem e) (k : x*e = e*x) : e*x = e := by
  have u := t.2.2 e (e*x) i (t.2.1 e x i).1
  rw [← mul_assoc,i,mul_assoc, k,← mul_assoc,i] at u
  exact u

theorem nil_universal (t : NilOverBand S) (x y : S) : Shift x y := by
  obtain ⟨n,i⟩ := t.1 x
  obtain ⟨m,j⟩ := t.1 y
  let l := n+m+1
  have ix : Idem (p x l) := by rw [show l = n+m+1 from rfl,add_word]; exact (t.2.1 _ _ i).1
  have iy : Idem (p y l) := by rw [show l = n+m+1 from rfl,add_word]; exact (t.2.1 _ _ j).2
  have a := stay t ix (commute_word x l)
  have b := stay t iy (commute_word y l)
  right
  refine ⟨l,p x l*p y l,p y l*p x l,?_,?_,?_,?_⟩
  · rw [← mul_assoc,commute_word,a,mul_assoc,b]
  · rw [← mul_assoc,commute_word,b,mul_assoc,a]
  · rw [← mul_assoc,mul_assoc (p x l),iy,t.2.2 _ _ ix iy]
  · rw [← mul_assoc,mul_assoc (p y l),ix,t.2.2 _ _ iy ix]

theorem universal_iff (h : ∃ e : S, Idem e) :
    (∀ x y : S, Shift x y) ↔ NilOverBand S := by
  obtain ⟨e,i⟩ := h
  exact ⟨fun c => universal_nil c i,nil_universal⟩

end ExtremeShift
