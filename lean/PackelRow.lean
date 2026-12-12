import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Packel

private theorem choose_increasing {m a b : ℕ} (hab : a ≤ b) (hb : b ≤ m / 2) :
    m.choose a ≤ m.choose b := by
  induction hab using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ k hk ih =>
    exact (Nat.choose_le_succ_of_lt_half_left (by omega : k < m / 2)).trans ih

private theorem choose_row {m l u : ℕ} (hu : l < u) (hm : u+l < m) :
    m.choose (l+1) ≤ m.choose u := by
  by_cases h : u ≤ m / 2
  · exact choose_increasing hu h
  · rw [← Nat.choose_symm (by omega : u ≤ m)]
    exact choose_increasing (by omega) (by omega)

theorem row_bound (m d k l u : ℕ) (hd : d ≤ m) (hl : 2*l < d) (hu : l < u) (hm : u+l < m) :
    (d:ℚ) * ((m.choose l:ℚ) / ((k:ℚ)+1+l)) ≤
      2 * ((u:ℚ) * ((m.choose u:ℚ) / ((k:ℚ)+u))) := by
  have h1 : (d:ℚ) ≤ 2 * ((m-l:ℕ):ℚ) := by
    exact_mod_cast (show d ≤ 2 * (m-l) by omega)
  have h2 : (m.choose l:ℚ) * ((m-l:ℕ):ℚ) =
      (m.choose (l+1):ℚ) * ((l:ℚ)+1) := by
    exact_mod_cast (Nat.choose_succ_right_eq m l).symm
  have h3 : (m.choose (l+1):ℚ) ≤ (m.choose u:ℚ) := by
    exact_mod_cast choose_row hu hm
  have h4 : ((l:ℚ)+1) * ((k:ℚ)+u) ≤ (u:ℚ) * ((k:ℚ)+1+l) := by
    have h : (l:ℚ)+1 ≤ u := by exact_mod_cast (show l+1 ≤ u by omega)
    calc
      _ = ((l:ℚ)+1)*k + u*(1+l:ℚ) := by ring
      _ ≤ (u:ℚ)*k + u*(1+l:ℚ) :=
        add_le_add_left (mul_le_mul_of_nonneg_right h (by positivity)) _
      _ = _ := by ring
  have hu' : 0 < u := by omega
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (2 * ((m-l:ℕ):ℚ)) * (m.choose l:ℚ) * ((k:ℚ)+u) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
    _ = 2 * ((m.choose l:ℚ) * ((m-l:ℕ):ℚ)) * ((k:ℚ)+u) := by ring
    _ = 2 * (m.choose (l+1):ℚ) * (((l:ℚ)+1) * ((k:ℚ)+u)) := by rw [h2]; ring
    _ ≤ 2 * (m.choose u:ℚ) * ((u:ℚ) * ((k:ℚ)+1+l)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) h4 (by positivity) (by positivity)
    _ = _ := by ring

end Packel

#print axioms Packel.row_bound
