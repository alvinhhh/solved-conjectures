import LevyLimit
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace LevyWeights

open Set Filter Real
open scoped Topology

open MeasureTheory

/-- The logarithmic interval contributed by one weight, before multiplication by that weight. -/
def window (h : ℝ → ℝ) (w ε : ℝ) : ℝ := ∫ s in ε..ε / w, h s⁻¹

variable {h : ℝ → ℝ} {w ε c : ℝ}

theorem window_bounds (hh : ConcaveOn ℝ (Ici 0) h) (hz : h 0 = 0)
    (hw : 0 < w) (hw' : w ≤ 1) (he : 0 < ε) :
    h ε⁻¹ / ε⁻¹ * (-log w) ≤ window h w ε ∧
    window h w ε ≤ h (ε / w)⁻¹ / (ε / w)⁻¹ * (-log w) := by
  have hab : ε ≤ ε / w := (le_div_iff₀ hw).mpr (mul_le_of_le_one_right he.le hw')
  have hb := he.trans_le hab
  have hc : ContinuousOn h (Ioi 0) := by
    simpa only [interior_Ici] using hh.continuousOn_interior
  have hi : ContinuousOn (fun s : ℝ => s⁻¹) (uIcc ε (ε / w)) := by
    rw [uIcc_of_le hab]
    exact continuousOn_inv₀.mono fun x hx => (he.trans_le hx.1).ne'
  have hj : IntervalIntegrable (fun s : ℝ => h s⁻¹) volume ε (ε / w) := by
    refine (hc.comp hi ?_).intervalIntegrable
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact inv_pos.mpr (he.trans_le hx.1)
  have ih (a : ℝ) : IntervalIntegrable (fun s : ℝ => a * s⁻¹) volume ε (ε / w) :=
    (continuousOn_const.mul hi).intervalIntegrable
  have iv (a : ℝ) : (∫ s in ε..ε / w, a * s⁻¹) = a * (-log w) := by
    rw [intervalIntegral.integral_const_mul,integral_inv_of_pos he hb,
      show (ε / w) / ε = w⁻¹ by field_simp,log_inv]
  constructor
  · rw [← iv]
    apply intervalIntegral.integral_mono_on hab (ih _) hj
    intro x hx
    have hx0 := he.trans_le hx.1
    have hix : x⁻¹ ≤ ε⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le he hx.1
    exact (le_div_iff₀ (inv_pos.mpr hx0)).mp (slope_anti hh hz (inv_pos.mpr hx0) hix)
  · rw [← iv]
    apply intervalIntegral.integral_mono_on hab hj (ih _)
    intro x hx
    have hx0 := he.trans_le hx.1
    have hix : (ε / w)⁻¹ ≤ x⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hx0 hx.2
    exact (div_le_iff₀ (inv_pos.mpr hx0)).mp (slope_anti hh hz (inv_pos.mpr hb) hix)

theorem window_limit (hh : ConcaveOn ℝ (Ici 0) h) (hz : h 0 = 0)
    (hl : Tendsto (fun x => h x / x) atTop (𝓝 c)) (hw : 0 < w) (hw' : w ≤ 1) :
    Tendsto (window h w) (𝓝[>] 0) (𝓝 (c * (-log w))) := by
  have hd : Tendsto (fun e : ℝ => e / w) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa only [zero_div] using
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0)).div_const w
    · filter_upwards [self_mem_nhdsWithin] with e he
      exact div_pos he hw
  have ha := hl.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (ha.mul_const (-log w)) ((ha.comp hd).mul_const (-log w)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with e he
    exact (window_bounds hh hz hw hw' he).1
  · filter_upwards [self_mem_nhdsWithin] with e he
    exact (window_bounds hh hz hw hw' he).2

variable {ι : Type*} [Fintype ι] {a b : ι → ℝ}

/-- Clipping drift relative to a single unweighted copy, in inverted coordinates. -/
def correction (h : ℝ → ℝ) (a : ι → ℝ) (ε : ℝ) : ℝ :=
  ∑ i, a i * window h (a i) ε

theorem correction_limit (hh : ConcaveOn ℝ (Ici 0) h) (hz : h 0 = 0)
    (hl : Tendsto (fun x => h x / x) atTop (𝓝 c)) (ha : Weights a) :
    Tendsto (correction h a) (𝓝[>] 0) (𝓝 (c * entropy a)) := by
  have e : c * entropy a = ∑ i, a i * (c * (-log (a i))) := by
    rw [entropy, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  unfold correction
  refine tendsto_finsetSum _ fun i _ => ?_
  rcases (ha.1 i).eq_or_lt with hi|hi
  · simp only [← hi,zero_mul]
    exact tendsto_const_nhds
  · exact (window_limit hh hz hl hi (ha.le_one i)).const_mul _

end LevyWeights

#print axioms LevyWeights.window
#print axioms LevyWeights.window_bounds
#print axioms LevyWeights.window_limit
#print axioms LevyWeights.correction
#print axioms LevyWeights.correction_limit
