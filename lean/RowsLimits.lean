import Mathlib.Tactic.Linarith

namespace TernaryRows

theorem budget_limits {a b q h D e i j : ℕ} (ha : h < a) (hb : 0 < b)
    (hi : i ≤ a) (hD : i ≤ D) (hj : j ≤ b+q) (he : j ≤ e)
    (hip : 0 < i) (hjp : 0 < j)
    (hc : b*i + D*j ≤ min i h + 3*i*j) :
    b ≤ 2*e+1 ∧ (b = 2*e+1 → D ≤ h) ∧
    (a ≤ D → a*b + D*min e (b+q) ≤ 3*a*min e (b+q) + h) := by
  have hij := Nat.mul_le_mul_right j hD
  have hie := Nat.mul_le_mul_left i he
  have hm₁ := Nat.min_le_left i h
  have hm₂ := Nat.min_le_right i h
  refine ⟨Nat.le_of_mul_le_mul_right ?_ hip, ?_, ?_⟩
  · nlinarith only [hc, hij, hie, hm₁]
  · intro hbe
    subst b
    have hmul : D*j ≤ i*j := by nlinarith only [hc, hie, hm₁]
    have hih : i ≤ h := by nlinarith only [hc, hij, hie, hm₂]
    exact (Nat.le_of_mul_le_mul_right hmul hjp).trans hih
  · intro had
    have hdj : h < D*j := ha.trans_le (had.trans (Nat.le_mul_of_pos_right D hjp))
    have hbj : b ≤ 3*j := by
      by_contra hn
      have hz := Nat.mul_le_mul_right i (Nat.le_of_not_ge hn)
      nlinarith only [hc, hdj, hz, hm₂]
    have hfull : a*b + D*j ≤ 3*a*j + h := by
      nlinarith only [hc, hm₂, hi, hbj]
    have hab : h < a*b := ha.trans_le (Nat.le_mul_of_pos_right a hb)
    have hda : D ≤ 3*a := by
      by_contra hn
      have hz := Nat.mul_le_mul_right j (Nat.le_of_not_ge hn)
      nlinarith only [hfull, hab, hz]
    have hj' : j ≤ min e (b+q) := le_min he hj
    nlinarith only [hfull, hda, hj']

end TernaryRows
