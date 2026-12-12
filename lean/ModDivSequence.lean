import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Integer recurrences and the reciprocal numerator at each shift. -/
namespace DigitTransfer
open Finset

/-- The coefficients are indexed from one. -/
def Recurrent (t : ℕ → ℕ) (q : ℕ → ℤ) (d : ℕ) : Prop :=
  0 < d ∧ ∀ m : ℕ, (t (m+d) : ℤ) +
    ∑ j ∈ range d, q (j+1) * (t (m+d-(j+1)) : ℤ) = 0

/-- Coefficient of z^i in (1 + q₁ z + ... + q_d z^d) times the m-shifted series, i ≤ d. -/
def coeff (t : ℕ → ℕ) (q : ℕ → ℤ) (m i : ℕ) : ℤ :=
  (t (m+i) : ℤ) + ∑ j ∈ range i, q (j+1) * (t (m+i-(j+1)) : ℤ)

/-- X^d Q(1/X), evaluated by Horner's rule. -/
def den (q : ℕ → ℤ) (X : ℤ) : ℕ → ℤ
  | 0 => 1
  | d+1 => X * den q X d + q (d+1)

/-- X^(d-1) P_m(1/X) for the generating function of (t(m+j))_j. -/
def num (t : ℕ → ℕ) (q : ℕ → ℤ) (X : ℤ) (m : ℕ) : ℕ → ℤ
  | 0 => 0
  | d+1 => X * num t q X m d + coeff t q m d

/-- Sum of the absolute values of the lower coefficients of the reciprocal denominator. -/
def weight (q : ℕ → ℤ) (d : ℕ) : ℕ :=
  ∑ j ∈ range d, (q (j+1)).natAbs

variable (t : ℕ → ℕ) (q : ℕ → ℤ) (X : ℤ) (m d : ℕ)

lemma coeff_succ : coeff t q m (d+1) = coeff t q (m+1) d + q (d+1) * (t m : ℤ) := by
  rw [coeff, sum_range_succ, ← add_assoc, coeff]
  rw [show m+(d+1)-(d+1) = m by omega, show m+(d+1) = m+1+d by omega]

lemma horner_shift : X * num t q X m d + coeff t q m d =
    (t m : ℤ) * den q X d + num t q X (m+1) d := by
  induction d with
  | zero => simp [num, den, coeff]
  | succ d ih =>
    simp only [num, coeff_succ, den]
    rw [ih]
    ring

lemma shift {t : ℕ → ℕ} {q : ℕ → ℤ} {d : ℕ} (h : Recurrent t q d) (X : ℤ) (m : ℕ) :
    X * num t q X m d = (t m : ℤ) * den q X d + num t q X (m+1) d := by
  have he : coeff t q m d = 0 := h.2 m
  simpa only [he, add_zero] using horner_shift t q X m d

end DigitTransfer
