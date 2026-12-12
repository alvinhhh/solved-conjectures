import RateDerivative
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Balance the two contributions to the reverse hazard at log 2.
After the shift the fast block has a smaller share. The density ratio
then decreases strictly at this time. -/
set_option autoImplicit false
noncomputable section
namespace ParallelRates
open Set

private theorem sign {M b c : ℝ} (hM : 0 < M) (hb : 28 ≤ b)
    (hl : 1/2 ≤ c) (hu : 2*b*c ≤ b+1) :
    1-b/2-1/(2*M) <
      2/3+c-(16/9+(b+1)*c+c^2/M)/(2/3+c) := by
  have hc : c < 2/3 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*b by linarith)
    linarith
  have hs : 0 < (2/3+c)/2-c^2 := by nlinarith
  have hsmall := div_pos hs hM
  have hlarge : 0 ≤ b/3-b*c/2-2+c^2-2*c/3 := by
    have hzero : 0 ≤ (c-1/2)*(c-1/6) :=
      mul_nonneg (by linarith) (by linarith)
    linarith only [hzero, hb, hu]
  have hd : 0 < 2/3+c := by linarith
  apply lt_of_mul_lt_mul_left _ hd.le
  have hident :
      (2/3+c)*(2/3+c-(16/9+(b+1)*c+c^2/M)/(2/3+c)) -
        (2/3+c)*(1-b/2-1/(2*M)) =
      b/3-b*c/2-2+c^2-2*c/3 + ((2/3+c)/2-c^2)/M := by
    field_simp
    ring
  exact sub_pos.mp (hident.symm ▸ add_pos_of_nonneg_of_pos hlarge hsmall)

private theorem slow_score {b : ℝ} {m : ℕ}
    (hm : 0 < (m : ℝ)) (hb : 0 < b)
    (he : Real.exp (b * Real.log 2) = (m:ℝ)*b+1) :
    score 1 b m (Real.log 2) = 1-b/2-1/(2*(m:ℝ)) := by
  have hr : rate 1 b m (Real.log 2) = 2 := by
    unfold rate
    rw [one_mul, Real.exp_log (by norm_num : (0:ℝ) < 2), he, add_sub_cancel_right]
    field_simp
    ring
  have hp : ratePrime 1 b m (Real.log 2) = -2-b-1/(m:ℝ) := by
    unfold ratePrime
    rw [one_mul, Real.exp_log (by norm_num : (0:ℝ) < 2), he, add_sub_cancel_right]
    field_simp
    ring
  rw [score, hr, hp]
  ring

private theorem shifted_score {b : ℝ} {m : ℕ}
    (hm : 0 < (m : ℝ)) (hb : 0 < b)
    (he : Real.exp (b * Real.log 2) = (m:ℝ)*b+1) :
    let c := (m:ℝ)*(b+1)/(2*(m:ℝ)*b+1)
    score 2 (b+1) m (Real.log 2) =
      2/3+c-(16/9+(b+1)*c+c^2/(m:ℝ))/(2/3+c) := by
  have h2 : Real.exp (2*Real.log 2) = 4 := by
    rw [two_mul, Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)]
    norm_num
  have h3 : Real.exp ((b+1)*Real.log 2) = 2*(m:ℝ)*b + 1 + 1 := by
    rw [add_mul, one_mul, Real.exp_add, he, Real.exp_log (by norm_num : (0:ℝ) < 2)]
    ring
  let c := (m:ℝ)*(b+1)/(2*(m:ℝ)*b+1)
  have hr : rate 2 (b+1) m (Real.log 2) = 2/3+c := by
    rw [rate, h2, h3, add_sub_cancel_right, show (4:ℝ)-1=3 by norm_num]
  have hp : ratePrime 2 (b+1) m (Real.log 2) =
      -(16/9+(b+1)*c+c^2/(m:ℝ)) := by
    rw [ratePrime, h2, h3, add_sub_cancel_right, show (4:ℝ)-1=3 by norm_num]
    unfold c
    field_simp
    ring
  change score 2 (b+1) m (Real.log 2) = 2/3+c-(16/9+(b+1)*c+c^2/(m:ℝ))/(2/3+c)
  rw [score, hr, hp]
  ring

theorem score_lt {m : ℕ} {b : ℝ} (hm : 1 ≤ (m : ℝ)) (hb : 28 ≤ b)
    (he : Real.exp (b * Real.log 2) = (m:ℝ)*b+1) :
    score 1 b m (Real.log 2) < score 2 (b+1) m (Real.log 2) := by
  have hM : 0 < (m:ℝ) := by linarith
  have hB : 0 < b := by linarith
  rw [slow_score hM hB he, shifted_score hM hB he]
  have hd : 0 < 2*(m:ℝ)*b+1 := by positivity
  apply sign hM hb
  · rw [le_div_iff₀ hd]
    linarith
  · rw [← mul_div_assoc, div_le_iff₀ hd]
    linarith

def densityRatio (m : ℕ) (b t : ℝ) :=
  deriv (block 1 b m) t / deriv (block 2 (b+1) m) t

theorem ratio_deriv_neg {m : ℕ} {b : ℝ} (hm : 1 ≤ (m : ℝ)) (hb : 28 ≤ b)
    (he : Real.exp (b * Real.log 2) = (m:ℝ)*b+1) :
    deriv (densityRatio m b) (Real.log 2) < 0 := by
  have ht := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hb0 : 0 < b := by linarith
  have hb1 : 0 < b+1 := by linarith
  have h2 : (0:ℝ) < 2 := by norm_num
  have hp := density_pos m zero_lt_one hb0 ht
  have hq := density_pos m h2 hb1 ht
  have ha := density_deriv m zero_lt_one hb0 ht
  have hd := density_deriv m h2 hb1 ht
  unfold densityRatio
  rw [(ha.fun_div hd hq.ne').deriv]
  apply div_neg_of_neg_of_pos _ (by positivity)
  linarith only [mul_lt_mul_of_pos_left (score_lt hm hb he) (mul_pos hp hq)]

theorem ratio_fails {m : ℕ} {b : ℝ} (hm : 1 ≤ (m : ℝ)) (hb : 28 ≤ b)
    (he : Real.exp (b * Real.log 2) = (m:ℝ)*b+1) :
    ¬ MonotoneOn (densityRatio m b) (Ioi 0) := by
  intro h
  have hd := h.derivWithin_nonneg (x:= Real.log 2)
  rw [derivWithin_of_isOpen isOpen_Ioi (show Real.log 2 ∈ Ioi (0:ℝ) from
    Real.log_pos (by norm_num))] at hd
  exact hd.not_gt (ratio_deriv_neg hm hb he)

#print axioms score_lt
#print axioms ratio_deriv_neg
#print axioms ratio_fails
end ParallelRates
