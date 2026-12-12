import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open MeasureTheory Real Set Filter
open scoped Topology

noncomputable section
namespace Elephant.Inversion

def tilt (b : ℝ) (h : ℝ → ℝ) (t : ℝ) := exp (b*t) * h t

structure Weighted (b : ℝ) (h : ℝ → ℝ) : Prop where
  meas : Measurable h
  neg : ∀ t, t < 0 → h t = 0
  int : Integrable (tilt b h)

def wnorm (b : ℝ) (h : ℝ → ℝ) := ∫ t, |tilt b h t|
def lap (h : ℝ → ℝ) (s : ℝ) := ∫ t, tilt (-s) h t
def denom (c r d : ℝ) (h : ℝ → ℝ) (s : ℝ) := c + d / (s+r) + lap h s
def conv (f g : ℝ → ℝ) (t : ℝ) := ∫ u, f u * g (t-u)

variable {a b s : ℝ} {f g : ℝ → ℝ}

theorem tilt_meas (a : ℝ) (hf : Measurable f) : Measurable (tilt a f) := by
  unfold tilt
  fun_prop

theorem wnorm_nonneg (b : ℝ) (f : ℝ → ℝ) : 0 ≤ wnorm b f :=
  integral_nonneg fun _ => abs_nonneg _

theorem Weighted.dom (hf : Weighted b f) (ha : a ≤ b) (t : ℝ) :
    |tilt a f t| ≤ |tilt b f t| := by
  by_cases ht : t < 0
  · simp [tilt, hf.neg t ht]
  simp only [tilt, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right ha (le_of_not_gt ht))) (abs_nonneg _)

theorem Weighted.lower (hf : Weighted b f) (ha : a ≤ b) : Weighted a f := by
  refine ⟨hf.meas, hf.neg, hf.int.mono (tilt_meas a hf.meas).aestronglyMeasurable ?_⟩
  exact ae_of_all _ (hf.dom ha)

theorem Weighted.integrable (hf : Weighted b f) (hb : 0 ≤ b) : Integrable f := by
  have hz : tilt 0 f = f := by ext t; simp [tilt]
  simpa only [hz] using (hf.lower hb).int

theorem Weighted.norm_mono (hf : Weighted b f) (ha : a ≤ b) :
    wnorm a f ≤ wnorm b f :=
  integral_mono (hf.lower ha).int.abs hf.int.abs (hf.dom ha)

theorem Weighted.lap_bound (hf : Weighted b f) (hs : -s ≤ b) :
    |lap f s| ≤ wnorm b f :=
  abs_integral_le_integral_abs.trans (hf.norm_mono hs)

theorem tilt_scale (a b : ℝ) (f : ℝ → ℝ) :
    tilt b (fun t => a * f t) = fun t => a * tilt b f t := by
  ext t
  exact mul_left_comm _ _ _

theorem Weighted.scale (hf : Weighted b f) (a : ℝ) :
    Weighted b (fun t => a * f t) := by
  refine ⟨measurable_const.mul hf.meas, fun t ht => by simp [hf.neg t ht], ?_⟩
  rw [tilt_scale]
  exact hf.int.const_mul _

theorem lap_scale (a : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    lap (fun t => a * f t) s = a * lap f s := by
  rw [lap, tilt_scale, integral_const_mul, lap]

theorem wnorm_scale (a b : ℝ) (f : ℝ → ℝ) :
    wnorm b (fun t => a * f t) = |a| * wnorm b f := by
  simp only [wnorm, tilt_scale, abs_mul, integral_const_mul]

theorem tilt_add (b : ℝ) (f g : ℝ → ℝ) :
    tilt b (fun t => f t + g t) = fun t => tilt b f t + tilt b g t := by
  ext t
  exact mul_add _ _ _

theorem Weighted.add (hf : Weighted b f) (hg : Weighted b g) :
    Weighted b (fun t => f t + g t) := by
  refine ⟨hf.meas.add hg.meas, fun t ht => by simp [hf.neg t ht, hg.neg t ht], ?_⟩
  rw [tilt_add]
  exact hf.int.add hg.int

theorem Weighted.lap_add (hf : Weighted b f) (hg : Weighted b g) (hs : -s ≤ b) :
    lap (fun t => f t + g t) s = lap f s + lap g s := by
  rw [lap, tilt_add, integral_add (hf.lower hs).int (hg.lower hs).int]
  rfl

theorem Weighted.norm_add (hf : Weighted b f) (hg : Weighted b g) :
    wnorm b (fun t => f t + g t) ≤ wnorm b f + wnorm b g := by
  unfold wnorm
  rw [← integral_add hf.int.abs hg.int.abs]
  refine integral_mono (hf.add hg).int.abs (hf.int.abs.add hg.int.abs) ?_
  intro t
  simp only [tilt_add]
  exact abs_add_le _ _

theorem Weighted.continuous_lap (hf : Weighted b f) :
    ContinuousOn (lap f) (Ici (-b)) := by
  refine continuousOn_of_dominated (F := fun s => tilt (-s) f)
    (fun s _ => (tilt_meas _ hf.meas).aestronglyMeasurable)
    (fun s hs => ae_of_all _ (hf.dom (neg_le.mpr hs))) hf.int.abs ?_
  exact ae_of_all _ fun t => by unfold tilt; fun_prop

end Elephant.Inversion
