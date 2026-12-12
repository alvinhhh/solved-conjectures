import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

namespace RationalPower

private theorem square_bound {F m n : ℕ} (hF : 0 < F) (hn : n < 16*F^2)
    (hm : 4*F*m ≤ n) : m^2 ≤ n := by
  have h : 16*F^2*m^2 ≤ 16*F^2*n := by
    nlinarith only [Nat.mul_le_mul hm hm, Nat.mul_le_mul_right n hn.le]
  exact Nat.le_of_mul_le_mul_left h (Nat.mul_pos (by decide) (Nat.pow_pos hF))

theorem choose_width {n F H : ℕ} (hn : 25 ≤ n) (hF : 0 < F)
    (h1 : 4*F^2 ≤ n) (h2 : n < 16*F^2) (h3 : 10*F ≤ n)
    (h4 : F ≤ 2*H) (h5 : 3*H ≤ 2*F)
    {φ : ℝ} (hlo : 8/5 < φ) (hhi : φ < 5/3) :
    ∃ m : ℕ, 2 ≤ m ∧ 3*(F*m+H) ≤ n ∧ m^2 ≤ n ∧
      (((F*m+H : ℕ) : ℝ) - φ*n/7)^2 ≤ (n : ℝ)/16 := by
  have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have fp : 0 < (F : ℝ) := by exact_mod_cast hF
  have h₁ : 4*(F : ℝ)^2 ≤ n := by exact_mod_cast h1
  have h₃ : 10*(F : ℝ) ≤ n := by exact_mod_cast h3
  have h₄ : (F : ℝ) ≤ 2*H := by exact_mod_cast h4
  have h₅ : 3*(H : ℝ) ≤ 2*F := by exact_mod_cast h5
  have lo := mul_lt_mul_of_pos_right hlo np
  have hi := mul_lt_mul_of_pos_right hhi np
  let x : ℝ := (φ*n/7 - H + (F : ℝ)/2) / F
  have hx : 2 ≤ x := by
    apply (le_div_iff₀ fp).mpr
    linarith only [lo, h₃, h₅, fp]
  let m := ⌊x⌋₊
  have hm : 2 ≤ m := Nat.le_floor (by simpa using hx)
  have left : (m : ℝ)*F ≤ φ*n/7 - H + (F : ℝ)/2 :=
    (le_div_iff₀ fp).mp (Nat.floor_le (show 0 ≤ x by linarith only [hx]))
  have right : φ*n/7 - H + (F : ℝ)/2 < ((m : ℝ)+1)*F :=
    (div_lt_iff₀ fp).mp (Nat.lt_floor_add_one x)
  refine ⟨m, hm, ?_, square_bound hF h2 ?_, ?_⟩
  · have h : 3*((F : ℝ)*m + H) ≤ n := by nlinarith only [left, hi, h₃, np]
    exact_mod_cast h
  · have h : 4*(F : ℝ)*m ≤ n := by nlinarith only [left, hi, h₄, np]
    exact_mod_cast h
  · push_cast
    nlinarith only [left, right, h₁]

end RationalPower
