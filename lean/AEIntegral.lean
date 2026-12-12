import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace AERound

open MeasureTheory

private theorem tail_weight (a b : ℕ) (t W : ℝ) (ht : t ∈ Set.Icc (1/2 : ℝ) 1)
    (hl : t * (1-t) * (t^a * (1-t)^b) ≤ W) :
    (1-t)^(b+1) ≤ (2 : ℝ)^(a+1) * W := by
  have ht' := sub_nonneg.mpr ht.2
  calc
    _ ≤ (2*t)^(a+1) * (1-t)^(b+1) :=
      le_mul_of_one_le_left (pow_nonneg ht' _) (one_le_pow₀ (by linarith [ht.1]))
    _ = (2 : ℝ)^(a+1) * (t * (1-t) * (t^a * (1-t)^b)) := by
      rw [mul_pow, pow_succ t, pow_succ (1-t)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

private theorem tail_slope (a b : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t^a * (1-t)^b ≤ ((b:ℝ)+1) * (1-t)^b := by
  exact mul_le_mul_of_nonneg_right
    ((pow_le_one₀ ht.1 ht.2).trans (by simp)) (pow_nonneg (sub_nonneg.mpr ht.2) _)

theorem round_low {q : ℝ → ℝ} (hd : Differentiable ℝ q) (hc : Continuous (deriv q))
    (hr : ∀ t ∈ Set.Icc (0:ℝ) 1, q t ∈ Set.Icc (0:ℝ) 1)
    (hm : MonotoneOn q (Set.Icc 0 1))
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 1, q t * (1-q t) ≤ t*(1-t)*deriv q t)
    (hn : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ deriv q t)
    (hh : q (1/2) ≤ 1/2) (a b : ℕ) (w : ℝ → ℝ) (hw : Continuous w)
    (hl : ∀ t ∈ Set.Icc (0:ℝ) 1, t*(1-t)*(t^a*(1-t)^b) ≤ w t) :
    (∫ t in (0:ℝ)..1, (t^a*(1-t)^b)*q t) ≤
      (2 + 2 * (2:ℝ)^(a+1)) * (∫ t in (0:ℝ)..1, w t * deriv q t) := by
  let u := fun t : ℝ => t^a * (1-t)^b
  let f := fun t => u t * q t
  let g := fun t => w t * deriv q t
  let K := (2:ℝ)^(a+1)
  let C := 2 + 2*K
  have hmid : (1/2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hu (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 ≤ u t :=
    mul_nonneg (pow_nonneg ht.1 _) (pow_nonneg (sub_nonneg.mpr ht.2) _)
  have hbase (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      u t * (q t * (1-q t)) ≤ g t := by
    calc
      _ ≤ u t * (t*(1-t)*deriv q t) := mul_le_mul_of_nonneg_left (hv t ht) (hu t ht)
      _ = t*(1-t)*u t * deriv q t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hl t ht) (hn t ht)
  have hq := hd.continuous
  have hf : Continuous f := by unfold f u; fun_prop
  have hg : Continuous g := hw.mul hc
  have hCg : Continuous (fun t => C * g t) := continuous_const.mul hg
  have hlo : (∫ t in (0:ℝ)..1/2, f t) ≤ ∫ t in (0:ℝ)..1/2, C * g t := by
    apply intervalIntegral.integral_mono_on hmid.1 (hf.intervalIntegrable _ _)
      (hCg.intervalIntegrable _ _)
    intro t ht
    have ht' : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1, ht.2.trans hmid.2⟩
    have hqt := (hm ht' hmid ht.2).trans hh
    have hq0 := (hr t ht').1
    have hg0 := (mul_nonneg (hu t ht')
      (mul_nonneg hq0 (sub_nonneg.mpr (hr t ht').2))).trans (hbase t ht')
    calc
      f t ≤ u t * (2 * (q t * (1-q t))) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [hqt, hq0]) (hu t ht')
      _ = 2 * (u t * (q t * (1-q t))) := by ring
      _ ≤ 2 * g t := mul_le_mul_of_nonneg_left (hbase t ht') (by norm_num)
      _ ≤ C * g t := mul_le_mul_of_nonneg_right (by unfold C K; simp) hg0
  -- Integrate the derivative of the tail factor times the increase of q.
  let F := fun t : ℝ => (1-t)^(b+1) * (q t - q (1/2))
  let D := fun t : ℝ => ((b:ℝ)+1) * (1-t)^b * (-1) * (q t - q (1/2)) +
    (1-t)^(b+1) * deriv q t
  have hD : Continuous D := by unfold D; fun_prop
  have hFD (t : ℝ) : HasDerivAt F (D t) t := by
    have hp := ((hasDerivAt_id' t).const_sub (1:ℝ)).pow (b+1)
    have hprod := hp.mul ((hd t).hasDerivAt.sub_const (q (1/2)))
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Pi.pow_apply] at hprod
    exact hprod
  have hzero : (∫ t in (1/2:ℝ)..1, D t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hFD t)
      (hD.intervalIntegrable _ _)]
    simp [F]
  have hhi : (∫ t in (1/2:ℝ)..1, f t) ≤ ∫ t in (1/2:ℝ)..1, C * g t := by
    have h2D : Continuous (fun t => 2 * D t) := continuous_const.mul hD
    have hcmp : (∫ t in (1/2:ℝ)..1, f t + 2 * D t) ≤
        ∫ t in (1/2:ℝ)..1, C * g t := by
      apply intervalIntegral.integral_mono_on hmid.2 ((hf.add h2D).intervalIntegrable _ _)
        (hCg.intervalIntegrable _ _)
      intro t ht
      have ht' : t ∈ Set.Icc (0:ℝ) 1 := ⟨hmid.1.trans ht.1, ht.2⟩
      have hdiff := sub_nonneg.mpr (hm hmid ht' ht.1)
      have hqt : q t ≤ 2 * (q t * (1-q t)) + 2 * (q t - q (1/2)) := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr (hr t ht').2) hdiff,
          mul_nonneg (hr t ht').1 (sub_nonneg.mpr hh)]
      have hs : u t * (q t - q (1/2)) ≤
          ((b:ℝ)+1) * (1-t)^b * (q t - q (1/2)) :=
        mul_le_mul_of_nonneg_right (tail_slope a b t ht') hdiff
      have hw' : (1-t)^(b+1) * deriv q t ≤ K * g t := by
        unfold g
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (tail_weight a b t (w t) ht (hl t ht')) (hn t ht')
      change f t + 2 * D t ≤ C * g t
      unfold f D C
      linear_combination mul_le_mul_of_nonneg_left hqt (hu t ht') +
        2 * hbase t ht' + 2 * hs + 2 * hw'
    rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (h2D.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hzero, mul_zero, add_zero] at hcmp
    exact hcmp
  have hsum := add_le_add hlo hhi
  rw [intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
        (hf.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hCg.intervalIntegrable _ _)
        (hCg.intervalIntegrable _ _), intervalIntegral.integral_const_mul] at hsum
  exact hsum


end AERound

#print axioms AERound.round_low
