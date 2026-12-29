import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Prime dilations of a list of shifts with a constant covering equation.
The shifts need not be distinct. -/

namespace TightCayley.Tiling

variable {I H : Type} [AddCommGroup H]

theorem prime_expansion {R : Type} [Semiring R] (F : I → R)
    (hc : ∀ i j, Commute (F i) (F j)) (s : Finset I) {q : ℕ} (hq : q.Prime) :
    ∃ z : R, (∑ i ∈ s, F i) ^ q = (∑ i ∈ s, F i ^ q) + q * z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp [zero_pow hq.ne_zero]⟩
  | @insert a s ha ih =>
    obtain ⟨z,hz⟩ := ih
    have h := Commute.sum_right s F (F a) (fun b _ => hc a b)
    obtain ⟨t,ht⟩ := h.exists_add_pow_prime_eq hq
    refine ⟨z + F a * (∑ i ∈ s, F i) * t,?_⟩
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ht, hz, mul_add, ← mul_assoc,
        ← mul_assoc]
    simp only [add_assoc]

abbrev Op (H : Type) := AddMonoid.End (H → ℕ)

def shift (u : H) : Op H where
  toFun f x := f (x + u)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem commute (u v : H) : Commute (shift u) (shift v) := by
  apply AddMonoidHom.ext
  intro f
  funext x
  exact congrArg f (add_right_comm x u v)

theorem shift_pow (u : H) (n : ℕ) (f : H → ℕ) (x : H) :
    (shift u ^ n) f x = f (x + n • u) := by
  induction n generalizing x with
  | zero => rw [pow_zero,zero_smul,add_zero]; rfl
  | succ n ih =>
    rw [pow_succ']
    change (shift u ^ n) f (x + u) = _
    rw [ih,add_assoc,add_comm u, succ_nsmul]

variable [Fintype I] (a : I → H)

def total : Op H := ∑ i, shift (a i)

omit [AddCommGroup H] in
theorem sum_apply (F : I → Op H) (f : H → ℕ) (x : H) :
    (∑ i, F i) f x = ∑ i, F i f x := by
  classical
  suffices h : ∀ s : Finset I, (∑ i ∈ s, F i) f x = ∑ i ∈ s, F i f x from h _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,← ih]
    rfl

theorem total_apply (f : H → ℕ) (x : H) :
    total a f x = ∑ i, f (x + a i) :=
  sum_apply _ _ _

theorem pow_shift_mod (f : H → ℕ) {q : ℕ} (hq : q.Prime) (x : H) :
    (total a ^ q) f x % q = (∑ i, f (x + q • a i)) % q := by
  obtain ⟨z,h⟩ := prime_expansion (fun i => shift (a i))
    (fun i j => commute (a i) (a j)) Finset.univ hq
  rw [total, h]
  change ((∑ i, shift (a i) ^ q) f x + q * z f x) % q = _
  rw [sum_apply, Nat.add_mul_mod_self_left]
  simp only [shift_pow]

variable {a} {f : H → ℕ} {r : ℕ}

def Covers (a : I → H) (f : H → ℕ) (r : ℕ) : Prop :=
  ∀ x : H, ∑ i, f (x + a i) = r

theorem Covers.power (h : Covers a f r) (n : ℕ) (x : H) :
    (total a ^ (n+1)) f x = Fintype.card I ^ n * r := by
  induction n generalizing x with
  | zero => rw [pow_one,total_apply,h x,pow_zero,one_mul]
  | succ n ih =>
    rw [pow_succ' _ (n+1)]
    change total a ((total a ^ (n+1)) f) x = _
    simp only [total_apply,ih,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul]
    rw [pow_succ',mul_assoc]

theorem Covers.dilate_mod (h : Covers a f r) {q : ℕ} (hq : q.Prime) (x : H) :
    (∑ i, f (x + q • a i)) % q = (Fintype.card I ^ (q-1) * r) % q := by
  have e := h.power (q-1) x
  rw [Nat.sub_add_cancel hq.pos] at e
  rw [← pow_shift_mod a f hq x, e]

end TightCayley.Tiling
