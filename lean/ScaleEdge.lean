import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace VoteScale

def hit (b T x : ℕ) : ℚ := if T ≤ x+b ∧ x<T then 1 else 0

def pot (n b d T k x : ℕ) : ℚ :=
  if x+b < T then 0
  else if x < T then ((n:ℚ)+1)*((x+b-T:ℕ):ℚ) + (k:ℚ)*d
  else ((n:ℚ)+1)*((b:ℚ)-1+d)

theorem pot_zero (n b d T k x : ℕ) (hb : 0 < b) : 0 ≤ pot n b d T k x := by
  have h : (1:ℚ) ≤ b := by exact_mod_cast hb
  unfold pot
  split
  · exact le_rfl
  · split
    · positivity
    · exact mul_nonneg (by positivity) (add_nonneg (sub_nonneg.mpr h) (by positivity))

private theorem slack (n b T x : ℕ) (hx : x < T) (hb : 0 < b) :
    ((n:ℚ)+1) * ((x+b-T:ℕ):ℚ) ≤ ((n:ℚ)+1) * ((b:ℚ)-1) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_sub_iff_add_le]
  exact_mod_cast (show x+b-T+1 ≤ b by omega)

theorem pot_top (n b d T x : ℕ) (hb : 0 < b) :
    pot n b d T n x + (d:ℚ)*hit b T x ≤ ((n:ℚ)+1)*((b:ℚ)-1+d) := by
  by_cases he : x+b < T
  · rw [pot, ite_eq_left he, hit, ite_eq_right (by omega), mul_zero, add_zero]
    have h : (1:ℚ) ≤ b := by exact_mod_cast hb
    exact mul_nonneg (by positivity) (add_nonneg (sub_nonneg.mpr h) (by positivity))
  rw [pot, ite_eq_right he, hit]
  by_cases hx : x < T
  · rw [ite_eq_left hx, ite_eq_left (by omega), mul_one]
    linarith only [slack n b T x hx hb]
  · rw [ite_eq_right hx, ite_eq_right (by omega), mul_zero, add_zero]

private theorem entry (n b d T k y v : ℕ) (hb : 0 < b) (hvd : v ≤ d) :
    (k:ℚ)*v*hit b T y ≤ pot n b d T k y := by
  by_cases hy : T ≤ y+b ∧ y<T
  · rw [hit, ite_eq_left hy, mul_one, pot, ite_eq_right (by omega), ite_eq_left hy.2]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hvd) (by positivity)).trans
      (le_add_of_nonneg_left (by positivity))
  · rw [hit, ite_eq_right hy, mul_zero]
    exact pot_zero n b d T k y hb

theorem pot_edge (n b d T k x w v : ℕ) (hb : 0 < b) (hk : k < n)
    (hvw : v ≤ w) (hvd : v ≤ d) :
    (d:ℚ)*hit b T x + ((n-k:ℕ):ℚ)*v*hit b T x + ((k:ℚ)+1)*v*hit b T (w+x) ≤
      pot n b d T (k+1) (w+x) - pot n b d T k x := by
  by_cases he : x+b < T
  · have hz : hit b T x = 0 := ite_eq_right (by omega : ¬ (T ≤ x+b ∧ x<T))
    have hp : pot n b d T k x = 0 := by rw [pot, ite_eq_left he]
    rw [hz, hp, mul_zero, mul_zero, zero_add, zero_add, sub_zero]
    simpa using entry n b d T (k+1) (w+x) v hb hvd
  have hy : ¬ w+x+b < T := by omega
  unfold pot hit
  rw [ite_eq_right hy, ite_eq_right he]
  by_cases hx : x < T
  · rw [ite_eq_left hx, ite_eq_left (by omega : T ≤ x+b ∧ x<T), mul_one, mul_one,
      Nat.cast_sub hk.le]
    by_cases hw : w+x < T
    · rw [ite_eq_left hw, ite_eq_left (by omega : T ≤ w+x+b ∧ w+x<T), mul_one,
        show w+x+b-T = w+(x+b-T) by omega, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      have h : (v:ℚ) ≤ w := by exact_mod_cast hvw
      linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n:ℚ)+1)]
    · rw [ite_eq_right hw, ite_eq_right (by omega : ¬ (T ≤ w+x+b ∧ w+x<T)),
        mul_zero, add_zero]
      have h : (v:ℚ) ≤ d := by exact_mod_cast hvd
      have hk' : (k:ℚ) ≤ n := by exact_mod_cast hk.le
      linarith only [slack n b T x hx hb, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hk')]
  · have hw : ¬ w+x < T := by omega
    rw [ite_eq_right hx, ite_eq_right hw, ite_eq_right (by omega : ¬ (T ≤ x+b ∧ x<T)),
      ite_eq_right (by omega : ¬ (T ≤ w+x+b ∧ w+x<T)), mul_zero, mul_zero, mul_zero,
      zero_add, zero_add, sub_self]

end VoteScale

#print axioms VoteScale.pot_zero
#print axioms VoteScale.pot_top
#print axioms VoteScale.pot_edge
