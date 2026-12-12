import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CriticalDirection

-- The scale represents the reduced argument exactly, with eleven guard digits.
private def scale : ℕ := 10^41 * 2^150
private def start (p : ℕ) : ℕ := scale + p * 10^11

-- Bias zero rounds down. Bias one gives a strict upper bound.
private def squares (a bias seed : ℕ) : ℕ → ℕ
  | 0 => seed
  | n+1 => (squares a bias seed n)^2 / a + bias

private theorem square_bounds (a l h n : ℕ) (ha : 0 < a) (z : ℝ)
    (hl : (l : ℝ) / a ≤ Real.exp z) (hh : Real.exp z ≤ (h : ℝ) / a) :
    (squares a 0 l n : ℝ) / a ≤ Real.exp (2^n * z) ∧
    Real.exp (2^n * z) ≤ (squares a 1 h n : ℝ) / a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  induction n with
  | zero => simpa [squares] using And.intro hl hh
  | succ n ih =>
    rw [show (2 : ℝ)^(n+1) * z = 2^n * z + 2^n * z by ring, Real.exp_add, ← sq]
    constructor
    · refine le_trans ?_ (pow_le_pow_left₀ (by positivity) ih.1 2)
      rw [div_pow, sq (a : ℝ), ← div_div, div_le_div_iff_of_pos_right ha', le_div_iff₀ ha']
      simp only [squares, Nat.add_zero]
      exact_mod_cast Nat.div_mul_le_self ((squares a 0 l n)^2) a
    · refine le_trans (pow_le_pow_left₀ (Real.exp_pos _).le ih.2 2) ?_
      rw [div_pow, sq (a : ℝ), ← div_div, div_le_div_iff_of_pos_right ha', div_le_iff₀ ha',
        mul_comm _ (a : ℝ)]
      rw [squares]
      exact_mod_cast (Nat.lt_mul_div_succ ((squares a 1 h n)^2) ha).le

private theorem exp_bounds (p lo hi : ℕ)
    (hz : (p : ℝ) / 10^30 / 2^150 < 1)
    (hl : (start p : ℝ) / scale ≤ (p : ℝ) / 10^30 / 2^150 + 1)
    (hh : 1 / (1 - (p : ℝ) / 10^30 / 2^150) ≤ ((start p + 1 : ℕ) : ℝ) / scale)
    (hlo : lo * scale ≤ squares scale 0 (start p) 150 * 10^28)
    (hhi : squares scale 1 (start p + 1) 150 * 10^28 ≤ hi * scale) :
    (lo : ℝ) / 10^28 ≤ Real.exp ((p : ℝ) / 10^30) ∧
    Real.exp ((p : ℝ) / 10^30) ≤ (hi : ℝ) / 10^28 := by
  let z := (p : ℝ) / 10^30 / 2^150
  have hu : Real.exp z ≤ 1 / (1 - z) := by
    rw [one_div, ← inv_inv (Real.exp z), ← Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) (sub_pos.mpr hz)).mpr (Real.one_sub_le_exp_neg z)
  have hs : 0 < scale := by unfold scale; positivity
  have hs' : (0 : ℝ) < scale := by exact_mod_cast hs
  have h := square_bounds scale (start p) (start p + 1) 150 hs z
    (hl.trans (Real.add_one_le_exp z)) (hu.trans hh)
  rw [show (2 : ℝ)^150 * z = (p : ℝ) / 10^30 from mul_div_cancel₀ _ (by positivity)] at h
  constructor
  · refine le_trans ?_ h.1
    rw [div_le_div_iff₀ (by positivity) hs']
    exact_mod_cast hlo
  · refine le_trans h.2 ?_
    rw [div_le_div_iff₀ hs' (by positivity)]
    exact_mod_cast hhi

theorem exp_x_bounds :
    5610254540886270684591797290307 / 10^28 ≤
      Real.exp (6329766277200386302418286227294 / 10^30) ∧
    Real.exp (6329766277200386302418286227294 / 10^30) ≤
      5610254540886270684591797290308 / 10^28 := by
  simpa only [Nat.cast_ofNat] using
    exp_bounds 6329766277200386302418286227294 5610254540886270684591797290307
      5610254540886270684591797290308 (by norm_num) (by norm_num [start, scale])
      (by norm_num [start, scale]) (by decide +kernel) (by decide +kernel)

theorem exp_y_bounds :
    89121137687111150193945434502369 / 10^28 ≤
      Real.exp (9095166727874532441121927850129 / 10^30) ∧
    Real.exp (9095166727874532441121927850129 / 10^30) ≤
      89121137687111150193945434502370 / 10^28 := by
  simpa only [Nat.cast_ofNat] using
    exp_bounds 9095166727874532441121927850129 89121137687111150193945434502369
      89121137687111150193945434502370 (by norm_num) (by norm_num [start, scale])
      (by norm_num [start, scale]) (by decide +kernel) (by decide +kernel)

#print axioms exp_x_bounds
#print axioms exp_y_bounds
end CriticalDirection
