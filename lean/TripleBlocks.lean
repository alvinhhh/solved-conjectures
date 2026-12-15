import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Factorizations for three generators in the two nonzero residue classes. -/
namespace TripleSpectrum

def Allowed (b z p : ℕ) : Prop :=
  3 ≤ p ∧ 3 * p < b ∧ 2 * b = z + 3 * p ∧ b % 3 ≠ 0

def mass (b z i u v : ℕ) := 3 * i + b * u + z * v

def height (i u v : ℕ) := max i (max u v)

def Reaches (b z x L : ℕ) : Prop := ∃ i u v, mass b z i u v = x ∧ height i u v = L

def Gap (b z x d : ℕ) : Prop :=
  0 < d ∧ ∃ L, Reaches b z x L ∧ Reaches b z x (L+d) ∧
    ∀ i u v, mass b z i u v = x → height i u v ≤ L ∨ L+d ≤ height i u v

def Delta (b z d : ℕ) : Prop := ∃ x, Gap b z x d

variable {b z p x i u v t r h : ℕ}

theorem residual (a : Allowed b z p) (e : mass b z i u v = x) :
    3*i + b*(u+2*v) = x + 3*p*v := by
  unfold mass at e
  nlinarith only [e, congrArg (· * v) a.2.2.1]

theorem indices (a : Allowed b z p) (e : mass b z i u v = x)
    (f : mass b z t r h = x) : (u+2*v) % 3 = (r+2*h) % 3 := by
  have e₁ := residual a e
  have e₂ := residual a f
  have hh : (b*(u+2*v)) % 3 = (b*(r+2*h)) % 3 := by
    rw [mul_assoc 3 p v] at e₁
    rw [mul_assoc 3 p h] at e₂
    omega
  rw [Nat.mul_mod b, Nat.mul_mod b (r+2*h)] at hh
  have m : b%3 = 1 ∨ b%3 = 2 := by have := a.2.2.2; omega
  rcases m with m|m <;> rw [m] at hh <;> omega

theorem earlier (a : Allowed b z p) (e : mass b z i u v = x)
    (f : mass b z t r h = x) (lt : u+2*v < r+2*h) :
    t + b ≤ i + p*h := by
  have md := indices a e f
  have hk : u+2*v+3 ≤ r+2*h := by omega
  have hh := Nat.mul_le_mul_left b hk
  nlinarith only [residual a e, residual a f, hh, Nat.zero_le (p*v)]

theorem later (a : Allowed b z p) (e : mass b z i u v = x)
    (f : mass b z t r h = x) (hr : r ≤ 1) (hh : h+1 ≤ p)
    (ge : r+2*h ≤ u+2*v) : height i u v ≤ height t r h := by
  have md := indices a e f
  obtain ⟨j,hj⟩ : ∃ j, u+2*v = r+2*h+3*j := ⟨(u+2*v-(r+2*h))/3,by omega⟩
  have ee : i + b*j + p*h = t + p*v := by
    nlinarith only [residual a e, residual a f, congrArg (b * ·) hj]
  have hp := a.1
  have eb := Nat.mul_le_mul_right j a.2.1.le
  have hv : v ≤ h + 2*j := by omega
  have hb := Nat.mul_le_mul_right j (show 3*p+1 ≤ b from a.2.1)
  have ht : i + (p+1)*j ≤ t := by nlinarith only [ee, hb, Nat.mul_le_mul_left p hv]
  have hu : p*u ≤ p*r + 2*t := by
    nlinarith only [ee,eb,congrArg (p * ·) hj,Nat.zero_le i,Nat.zero_le (p*j)]
  unfold height
  refine max_le (by omega) (max_le ?_ ?_)
  · by_contra! hbad
    by_cases hz : t = 0
    · have le : r+1 ≤ u := by omega
      have hw := Nat.mul_le_mul_left p le
      rw [Nat.mul_add, Nat.mul_one] at hw
      omega
    have hw := Nat.mul_le_mul_left p (show r+t ≤ u by omega)
    rw [Nat.mul_add] at hw
    have hpt := Nat.mul_le_mul_right t hp
    omega
  · by_cases hj0 : j = 0
    · omega
    have hjp : p+1 ≤ (p+1)*j := Nat.le_mul_of_pos_right (p+1) (by omega)
    have hw := Nat.mul_le_mul_right (j-1) (show 2 ≤ p+1 by omega)
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one] at hw
    omega

end TripleSpectrum
