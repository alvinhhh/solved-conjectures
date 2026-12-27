import Mathlib.Data.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer points on the trade hyperplane

The inverse is integral on the entire plane. Its coefficients implement
a polynomial Bézout identity, so no separate divisibility lemmas are needed.
-/

namespace TradeSpectrum

def a (h : ℤ) : ℤ := (h+1)*(2*h+1)
def b (h : ℤ) : ℤ := (h+1)^2
def c (h : ℤ) : ℤ := 1+h-h^2
def d (h : ℤ) : ℤ := 2*h^2+6*h+3

def plane (h u v s z : ℤ) : ℤ := a h*u+b h*v+c h*s-d h*z

def limit (h u v s z : ℤ) : Prop :=
  -h ≤ u ∧ u ≤ 1 ∧ -h ≤ v ∧ v ≤ h+1 ∧ -h-2 ≤ s ∧ s ≤ 1 ∧ 0 ≤ z ∧ z ≤ h

def allowed (h x y z : ℤ) : Prop :=
  (x = 0 ∧ y = 0 ∧ z = 0) ∨ (x = 1 ∧ y = 1 ∧ z = h) ∨
  (x = 1 ∧ y = 0 ∧ z = 0) ∨ (x = 0 ∧ y = 1 ∧ z = 0) ∨
  (x = 0 ∧ y = 0 ∧ z = 1)

theorem plane_eq (h x y z : ℤ) :
    plane h (z+x-h*y) (z-h*x+(h+1)*y) (z-(h+1)*(x+y)) z = 0 := by
  unfold plane a b c d
  ring

theorem plane_inverse {h u v s z : ℤ} (eq : plane h u v s z = 0) :
    ∃ x y : ℤ, u = z+x-h*y ∧ v = z-h*x+(h+1)*y ∧ s = z-(h+1)*(x+y) := by
  let y := -(1+(h+1)*(2-h))*(h*(u-z)+(v-z))+(2-h)^2*(z-s-(h+1)*(u-z))
  let x := u-z+h*y
  refine ⟨x, y, by unfold x; ring, ?_, ?_⟩
  · unfold x y
    unfold plane a b c d at eq
    linear_combination (2-h)^2 * eq
  · unfold x y
    unfold plane a b c d at eq
    linear_combination -(1+(h+1)*(2-h)) * eq

theorem limit_iff {h : ℤ} (hh : 1 ≤ h) (x y z : ℤ) :
    limit h (z+x-h*y) (z-h*x+(h+1)*y) (z-(h+1)*(x+y)) z ↔ allowed h x y z := by
  constructor
  · rintro ⟨_,hu,_,hv,hs,hs',hz,hz'⟩
    have lo : 0 ≤ x+y := by
      by_contra! neg
      nlinarith [mul_nonneg (show 0 ≤ h+1 by omega) (show 0 ≤ -(x+y)-1 by omega)]
    have hi : x+y ≤ 2 := by
      by_contra! neg
      nlinarith [mul_nonneg (show 0 ≤ h+1 by omega) (show 0 ≤ x+y-3 by omega)]
    have hx : 0 ≤ x := by
      by_contra! neg
      nlinarith [mul_nonneg (show 0 ≤ h by omega) (show 0 ≤ -x-1 by omega),
        mul_nonneg (show 0 ≤ h+1 by omega) (show 0 ≤ y-1 by omega)]
    have hy : 0 ≤ y := by
      by_contra! neg
      nlinarith [mul_nonneg (show 0 ≤ h by omega) (show 0 ≤ -y-1 by omega)]
    have hx' : x ≤ 1 := by
      by_contra! neg
      have : y = 0 := by omega
      rw [this, mul_zero] at hu
      omega
    have hy' : y ≤ 1 := by
      by_contra! neg
      have h0 : x = 0 := by omega
      have h2 : y = 2 := by omega
      rw [h0,h2,mul_zero] at hv
      omega
    rcases show x = 0 ∨ x = 1 by omega with rfl|rfl <;>
      rcases show y = 0 ∨ y = 1 by omega with rfl|rfl <;>
      simp only [mul_zero, mul_one, zero_add, add_zero] at hu hv hs <;>
      norm_num [allowed] <;> omega
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;>
      simp only [limit, mul_zero, mul_one, zero_add, add_zero] <;> omega

end TradeSpectrum

#print axioms TradeSpectrum.plane_eq
#print axioms TradeSpectrum.plane_inverse
#print axioms TradeSpectrum.limit_iff
