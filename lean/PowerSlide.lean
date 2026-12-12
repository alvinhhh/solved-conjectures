import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.GCD.Basic

namespace RationalPower

abbrev Bits := ℕ → Bool

def ones (w : Bits) (s l : ℕ) : ℕ :=
  ∑ i ∈ Finset.range l, if w (s+i) then 1 else 0

def EqualShift (w : Bits) (s p l : ℕ) : Prop :=
  ∀ i < l, w (s+i) = w (s+i+p)

structure Patch (w : Bits) (n s p e : ℕ) : Prop where
  pos : 0 < p
  fits : s + 2*p + e ≤ n
  shift : EqualShift w s p (p+e)
  cop : Nat.Coprime p (ones w s p)

theorem slide {w : Bits} {s p l : ℕ}
    (h : EqualShift w s p l) (d : ℕ) (hd : d ≤ l) :
    ones w (s+d) p = ones w s p := by
  induction d with
  | zero => rfl
  | succ d ih =>
    refine Eq.trans ?_ (ih (Nat.le_of_succ_le hd))
    let f (i : ℕ) := if w (s+d+i) then 1 else 0
    have step := (Finset.sum_range_succ' f p).symm.trans (Finset.sum_range_succ f p)
    have ends : f 0 = f p := by simp only [f, Nat.add_zero, h d hd]
    rw [ends] at step
    simpa only [ones, f, Nat.add_succ, Nat.succ_add, Nat.add_zero] using
      Nat.add_right_cancel step

theorem rectangle {w : Bits} {s p d : ℕ}
    (hp : EqualShift w s p d) (hd : EqualShift w s d p) :
    d * ones w s p = p * ones w s d := by
  calc
    d * ones w s p = ∑ _i ∈ Finset.range d, ones w s p := by simp
    _ = ∑ i ∈ Finset.range d, ones w (s+i) p := by
      exact Finset.sum_congr rfl fun i hi => (slide hp i (Finset.mem_range.mp hi).le).symm
    _ = ∑ j ∈ Finset.range p, ones w (s+j) d := by
      unfold ones
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
        rw [Nat.add_right_comm s i j]
    _ = ∑ _j ∈ Finset.range p, ones w s d := by
      exact Finset.sum_congr rfl fun j hj => slide hd j (Finset.mem_range.mp hj).le
    _ = p * ones w s d := by simp

theorem no_short_shift {w : Bits} {s p d : ℕ}
    (hp : EqualShift w s p d) (hd : EqualShift w s d p)
    (hc : Nat.Coprime p (ones w s p)) (hd0 : 0 < d) (hdp : d < p) :
    False := by
  have hdiv : p ∣ d * ones w s p := ⟨ones w s d, rectangle hp hd⟩
  exact Nat.not_le_of_lt hdp (Nat.le_of_dvd hd0 (hc.dvd_of_dvd_mul_right hdiv))

end RationalPower
