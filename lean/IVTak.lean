import IVDefs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Round

noncomputable section
namespace Inverse

def nearInt (x : ℝ) : ℝ := |x - round x|

/-- Twice the Takagi function with n terms. It stabilizes on the dyadic grid. -/
def tak : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, x => 2 * nearInt x + tak n (2*x) / 2

theorem tak_nonneg (n : ℕ) (x : ℝ) : 0 ≤ tak n x := by
  induction n generalizing x with
  | zero => simp [tak]
  | succ n ih =>
    rw [tak, nearInt]
    have := ih (2*x)
    positivity

theorem tak_subadd (n : ℕ) (x y : ℝ) : tak n (x+y) ≤ tak n x + tak n y := by
  induction n generalizing x y with
  | zero => simp [tak]
  | succ n ih =>
    have h := round_le (x+y) (round x + round y)
    rw [Int.cast_add, show x+y-(↑(round x)+↑(round y)) = (x-↑(round x))+(y-↑(round y)) by ring] at h
    simp only [tak, nearInt, mul_add 2 x y]
    linarith [ih (2*x) (2*y), h.trans (abs_add_le _ _)]

theorem tak_shift (n : ℕ) (x : ℝ) (a : ℤ) : tak n (x+a) = tak n x := by
  induction n generalizing x a with
  | zero => rfl
  | succ n ih =>
    rw [tak, tak, show 2*(x+a)=2*x+((2*a:ℤ):ℝ) by push_cast; ring, ih]
    simp only [nearInt, round_add_intCast, Int.cast_add]
    ring_nf

theorem tak_neg (n : ℕ) (x : ℝ) : tak n (-x) = tak n x := by
  have help (u : ℝ) : nearInt (-u) ≤ nearInt u := by
    have h := round_le (-u) (-round u)
    rw [Int.cast_neg, show -u - -↑(round u) = -(u-↑(round u)) by ring, abs_neg] at h
    exact h
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have h : nearInt (-x) = nearInt x := le_antisymm (help x) (by simpa using help (-x))
    rw [tak, tak, h, mul_neg, ih]

theorem tak_flip (n : ℕ) (x : ℝ) : tak n (1-x) = tak n x := by
  rw [show 1-x = -x+((1:ℤ):ℝ) by simp; ring, tak_shift, tak_neg]

theorem near_low {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1/2) : nearInt x = x := by
  rw [nearInt, abs_sub_round_eq_min]
  have hf : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx, by linarith⟩
  rw [hf, min_eq_left (by linarith)]

theorem near_high {x : ℝ} (hx : 1/2 ≤ x) (hy : x ≤ 1) : nearInt x = 1-x := by
  rcases hy.eq_or_lt with rfl | hl
  · simp [nearInt]
  rw [nearInt, abs_sub_round_eq_min]
  have hf : Int.fract x = x := Int.fract_eq_self.mpr ⟨by linarith, hl⟩
  rw [hf, min_eq_right (by linarith)]

end Inverse

#print axioms Inverse.tak_nonneg
#print axioms Inverse.tak_subadd
#print axioms Inverse.tak_shift
#print axioms Inverse.tak_neg
#print axioms Inverse.tak_flip
#print axioms Inverse.near_low
#print axioms Inverse.near_high
