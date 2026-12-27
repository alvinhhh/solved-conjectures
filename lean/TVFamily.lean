import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# A three-class family with an arbitrary prescribed denominator

Player counts are translated by a losing profile. The three capacities are
p, b, a. The score here is integral, scaled by d from the eventual real optimum.
-/

namespace ThreeVote.Family

def p (d : ℤ) := d + 1
def b (d : ℤ) := d * p d - 1
def a (d : ℤ) := d ^ 2 + p d * b d
def ell (d : ℤ) := d * (d + 3)
def f (d : ℤ) := a d - ell d

def box (d x y z : ℤ) : Prop :=
  1 - p d ≤ x ∧ x ≤ 1 ∧ 1 - b d ≤ y ∧ y ≤ 1 ∧ -ell d ≤ z ∧ z ≤ f d

def score (d x y z : ℤ) : ℤ :=
  b d * a d * x + p d * a d * y + p d * b d * z

variable {d : ℤ}

theorem parameters (hd : 2 ≤ d) :
    d < p d ∧ p d < b d ∧ b d < a d ∧ 0 < ell d ∧ 1 ≤ f d := by
  have hp : 3 ≤ p d := by unfold p; omega
  have hb : p d < b d := by unfold b; nlinarith
  have ha : b d < a d := by unfold a; nlinarith
  have hel : 0 < ell d := by unfold ell; positivity
  refine ⟨by unfold p; omega, hb, ha, hel, ?_⟩
  unfold f a ell
  have h : 5 ≤ b d := by unfold b; nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr h), show p d = d + 1 from rfl]

private theorem small_multiple {x t : ℤ} (lo : -t < x) (hi : x < t)
    (h : t ∣ x) : x = 0 := by
  obtain ⟨k, rfl⟩ := h
  have ht : 0 < t := by omega
  rcases lt_trichotomy k 0 with h | h | h
  · have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) ht.le
    omega
  · simp [h]
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) ht.le
    omega

theorem integer_identity (d x y z : ℤ) :
    p d * score d x y z - y =
      b d * (p d * a d * x + (p d ^ 3 + b d + 2) * y + p d ^ 2 * z) := by
  unfold score a b p
  ring

theorem score_gap (hd : 2 ≤ d) {x y z : ℤ} (h : box d x y z) :
    score d x y z ≤ 0 ∨ d ≤ score d x y z := by
  obtain ⟨hx, hx', hy, hy', _, hz⟩ := h
  obtain ⟨hp, hb, _⟩ := parameters hd
  generalize he : score d x y z = t
  by_cases ht : t ≤ 0
  · exact Or.inl ht
  right
  by_contra! htd
  have xd : p d ∣ x + t := by
    refine ⟨(d * a d - (d - 1 + b d)) * x + a d * y + b d * z, ?_⟩
    rw [← he]
    unfold score a b p
    ring
  have ix : x + t = 0 := small_multiple (by omega) (by omega) xd
  have yd : b d ∣ p d * t - y - b d := by
    use p d * a d * x + (p d ^ 3 + b d + 2) * y + p d ^ 2 * z - 1
    rw [← he, integer_identity]
    ring
  have iy : p d * t - y - b d = 0 := by
    have pl := mul_le_mul_of_nonneg_left (show 1 ≤ t by omega) (show 0 ≤ p d by omega)
    have pu := mul_le_mul_of_nonneg_left (show t ≤ d-1 by omega) (show 0 ≤ p d by omega)
    have bd : b d = d * p d - 1 := rfl
    exact small_multiple (by linarith) (by linarith) yd
  have eq : p d * b d * (z - f d - (d-t) * (d+3)) = 0 := by
    rw [show x = -t by omega, show y = p d * t - b d by omega] at he
    unfold score a b p at he
    unfold f a ell b p
    linear_combination he
  have pp : 0 < p d := by omega
  have bp : 0 < b d := by omega
  have ne := mul_ne_zero pp.ne' bp.ne'
  have hz' := (mul_eq_zero.mp eq).resolve_left ne
  have : 0 < (d - t) * (d + 3) := mul_pos (by omega) (by omega)
  omega

theorem score_tight (d : ℤ) :
    score d (1 - p d) 1 (f d) = d ∧
    score d 1 (1 - b d) (f d) = d ∧
    score d 1 1 (-ell d) = d ∧
    score d (p d - 1) (b d - 1) (ell d) + d = 2 * p d * b d * a d := by
  unfold score f a ell b p
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem tight_box (hd : 2 ≤ d) :
    box d 0 0 0 ∧ box d (1-p d) 1 (f d) ∧ box d 1 (1-b d) (f d) ∧
    box d 1 1 (-ell d) := by
  obtain ⟨hp,hb,_,hl,hf⟩ := parameters hd
  unfold box
  omega

end ThreeVote.Family

#print axioms ThreeVote.Family.parameters
#print axioms ThreeVote.Family.integer_identity
#print axioms ThreeVote.Family.score_gap
#print axioms ThreeVote.Family.score_tight
#print axioms ThreeVote.Family.tight_box
