import DirectionDensity
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CriticalDirection

private theorem time_pos : 0 < Real.log (6 / 5 : ℝ) := by
  exact Real.log_pos (by norm_num)

private theorem exp_at (n : ℕ) :
    Real.exp ((n : ℝ) * Real.log (6 / 5 : ℝ)) = (6 / 5 : ℝ) ^ n := by
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]

private theorem phi_scale {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    phi (a*t) (b*t) = t *
      (b * ((Real.exp (a*t)-1)/a) + a * ((Real.exp (b*t)-1)/b) - 2) /
      (((Real.exp (a*t)-1)/a) + ((Real.exp (b*t)-1)/b)) := by
  have heA : 0 < Real.exp (a*t)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha ht))
  have heB : 0 < Real.exp (b*t)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hb ht))
  have hd := (add_pos (div_pos heA ha) (div_pos heB hb)).ne'
  unfold phi F
  field_simp [ha.ne', hb.ne', ht.ne', hd]

private theorem score_lt :
    phi (28 * Real.log (6/5)) (50 * Real.log (6/5)) <
      phi (27 * Real.log (6/5)) (38 * Real.log (6/5)) := by
  rw [phi_scale (by norm_num) (by norm_num) time_pos,
    phi_scale (by norm_num) (by norm_num) time_pos]
  have h27 := exp_at 27
  have h28 := exp_at 28
  have h38 := exp_at 38
  have h50 := exp_at 50
  norm_num only [Nat.cast_ofNat] at h27 h28 h38 h50
  rw [h27, h28, h38, h50]
  norm_num
  nlinarith [time_pos]

theorem twelve_derivative :
    deriv (fun t => density 27 38 t / density 28 50 t) (Real.log (6/5)) < 0 := by
  rw [(ratio_deriv (by norm_num) (by norm_num) (by norm_num) (by norm_num) time_pos).deriv]
  exact mul_neg_of_pos_of_neg
    (div_pos (div_pos (density_pos (by norm_num) (by norm_num) time_pos)
      (density_pos (by norm_num) (by norm_num) time_pos)) time_pos)
    (sub_neg.mpr score_lt)

theorem twelve_fails :
    ¬ MonotoneOn (fun t => density 27 38 t / density 28 50 t) (Set.Ioi 0) := by
  intro hm
  have hd := hm.derivWithin_nonneg (x := Real.log (6/5))
  rw [derivWithin_of_isOpen isOpen_Ioi
    (show Real.log (6/5) ∈ Set.Ioi 0 from time_pos)] at hd
  exact twelve_derivative.not_ge hd

#print axioms twelve_derivative
#print axioms twelve_fails

end CriticalDirection
