import RateAnswer
import UniformScore

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace UniformRaise
open ParallelRates Filter Set Topology

private theorem score_comparison {b t : ℝ} {m : ℕ} (hb : 0 < b) (ht : 0 < t)
    (hs : score 1 b m t < score 2 (b+1) m t) :
    deriv (fun z => density (rates m 1 b) z / density (rates m 2 (b+1)) z) t < 0 := by
  have hv := add_pos hb one_pos
  have hp := density_pos m one_pos hb ht
  have hq := density_pos m zero_lt_two hv ht
  have he : (fun z => density (rates m 1 b) z / density (rates m 2 (b+1)) z)
      =ᶠ[𝓝 t] densityRatio m b := by
    filter_upwards [eventually_gt_nhds ht] with z hz
    rw [rates_density m one_pos hb hz, rates_density m zero_lt_two hv hz]
    rfl
  rw [he.deriv_eq]
  unfold densityRatio
  rw [((density_deriv m one_pos hb ht).fun_div (density_deriv m zero_lt_two hv ht) hq.ne').deriv]
  apply div_neg_of_neg_of_pos _ (by positivity)
  linarith only [mul_lt_mul_of_pos_left hs (mul_pos hp hq)]

theorem fixed_derivative :
    deriv (fun t => density (rates 1166904 1 1768650000) t /
      density (rates 1166904 2 1768650001) t) (1/10^8) < 0 := by
  have he : (1768650001 : ℝ) = 1768650000 + 1 := by norm_num
  rw [he]
  apply score_comparison (by norm_num) (by norm_num)
  rw [← he]
  exact sharp_score

theorem fixed_failure : ¬ LR (rates 1166904 1 1768650000) (rates 1166904 2 1768650001) := by
  intro hm
  unfold LR at hm
  have hd := hm.derivWithin_nonneg (x := 1/10^8)
  rw [derivWithin_of_isOpen isOpen_Ioi (show 1/10^8 ∈ Ioi (0 : ℝ) by norm_num)] at hd
  exact fixed_derivative.not_ge hd

#print axioms fixed_derivative
#print axioms fixed_failure
end UniformRaise
