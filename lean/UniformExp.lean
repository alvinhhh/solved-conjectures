import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace UniformRaise

-- The scale represents the reduced argument exactly, with fifty-two guard digits.
private def scale : ℕ := 10^60 * 2^216
private def start (p : ℕ) : ℕ := scale + p * 10^52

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
    (hz : (p : ℝ) / 10^8 / 2^216 < 1)
    (hl : (start p : ℝ) / scale ≤ (p : ℝ) / 10^8 / 2^216 + 1)
    (hh : 1 / (1 - (p : ℝ) / 10^8 / 2^216) ≤ ((start p + 1 : ℕ) : ℝ) / scale)
    (hlo : lo * scale ≤ squares scale 0 (start p) 216 * 10^50)
    (hhi : squares scale 1 (start p + 1) 216 * 10^50 ≤ hi * scale) :
    (lo : ℝ) / 10^50 ≤ Real.exp ((p : ℝ) / 10^8) ∧
    Real.exp ((p : ℝ) / 10^8) ≤ (hi : ℝ) / 10^50 := by
  let z := (p : ℝ) / 10^8 / 2^216
  have hu : Real.exp z ≤ 1 / (1 - z) := by
    rw [one_div, ← inv_inv (Real.exp z), ← Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) (sub_pos.mpr hz)).mpr (Real.one_sub_le_exp_neg z)
  have hs : 0 < scale := by unfold scale; positivity
  have hs' : (0 : ℝ) < scale := by exact_mod_cast hs
  have h := square_bounds scale (start p) (start p + 1) 216 hs z
    (hl.trans (Real.add_one_le_exp z)) (hu.trans hh)
  rw [show (2 : ℝ)^216 * z = (p : ℝ) / 10^8 from mul_div_cancel₀ _ (by positivity)] at h
  constructor
  · refine le_trans ?_ h.1
    rw [div_le_div_iff₀ (by positivity) hs']
    exact_mod_cast hlo
  · refine le_trans h.2 ?_
    rw [div_le_div_iff₀ hs' (by positivity)]
    exact_mod_cast hhi

theorem exp_one :
    100000001000000005000000016666666708333333416666666 / 10^50 ≤ Real.exp (1 / 10^8) ∧
    Real.exp (1 / 10^8) ≤ 100000001000000005000000016666666708333333416666667 / 10^50 := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    exp_bounds 1 100000001000000005000000016666666708333333416666666
      100000001000000005000000016666666708333333416666667 (by norm_num) (by norm_num [start, scale])
      (by norm_num [start, scale]) (by decide +kernel) (by decide +kernel)

theorem exp_two :
    100000002000000020000000133333334000000002666666675 / 10^50 ≤ Real.exp (2 / 10^8) ∧
    Real.exp (2 / 10^8) ≤ 100000002000000020000000133333334000000002666666676 / 10^50 := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    exp_bounds 2 100000002000000020000000133333334000000002666666675
      100000002000000020000000133333334000000002666666676 (by norm_num) (by norm_num [start, scale])
      (by norm_num [start, scale]) (by decide +kernel) (by decide +kernel)

theorem exp_big :
    4798984576833362554470608929801287486866331694244584227091 / 10^50 ≤ Real.exp (1768650000 / 10^8) ∧
    Real.exp (1768650000 / 10^8) ≤ 4798984576833362554470608929801287486866331694244584227092 / 10^50 := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    exp_bounds 1768650000 4798984576833362554470608929801287486866331694244584227091
      4798984576833362554470608929801287486866331694244584227092 (by norm_num) (by norm_num [start, scale])
      (by norm_num [start, scale]) (by decide +kernel) (by decide +kernel)

theorem exp_big_one :
    4798984624823208562753464116006269313546989811128648868880 / 10^50 ≤ Real.exp (1768650001 / 10^8) ∧
    Real.exp (1768650001 / 10^8) ≤ 4798984624823208562753464116006269313546989811128648868881 / 10^50 := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    exp_bounds 1768650001 4798984624823208562753464116006269313546989811128648868880
      4798984624823208562753464116006269313546989811128648868881 (by norm_num) (by norm_num [start, scale])
      (by norm_num [start, scale]) (by decide +kernel) (by decide +kernel)

#print axioms exp_one
#print axioms exp_two
#print axioms exp_big
#print axioms exp_big_one
end UniformRaise
