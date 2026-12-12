import ElephantInversion
import ElephantHalfLine
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Real Set Elephant.Inversion
noncomputable section
namespace Elephant.Kernel

def ray (l : ℝ) := (Ioi (0:ℝ)).indicator (fun t => exp (-l*t))

theorem ray_weighted {l : ℝ} (hl : 0 < l) : Weighted 0 (ray l) := by
  apply weighted_indicator (by fun_prop) measurableSet_Ioi Ioi_subset_Ici_self
  have he : tilt 0 (fun t => exp (-l*t)) = fun t => exp (-l*t) := by ext t; simp [tilt]
  rw [he]
  exact integrableOn_exp_mul_Ioi (neg_neg_of_pos hl) 0

theorem ray_lap {l s : ℝ} (hl : 0 < l) (hs : 0 ≤ s) :
    lap (ray l) s = 1 / (s+l) := by
  rw [ray, lap_indicator measurableSet_Ioi]
  simp_rw [← exp_add, ← add_mul, ← neg_add]
  rw [integral_exp_mul_Ioi (by linarith), mul_zero, exp_zero, neg_div_neg_eq]

theorem ray_nonneg (l t : ℝ) : 0 ≤ ray l t := by
  exact indicator_nonneg (fun x _ => (exp_pos _).le) _

theorem ray_shift {l u : ℝ} (hu : 0 ≤ u) (t : ℝ) :
    ray l (t-u) ≤ exp (l*u) * ray l t := by
  by_cases h : 0 < t-u
  · have ht : 0 < t := by linarith
    simp only [ray, indicator_of_mem (mem_Ioi.mpr h), indicator_of_mem (mem_Ioi.mpr ht),
      ← exp_add, show -l*(t-u) = l*u + -l*t by ring, le_refl]
  · rw [ray, indicator_of_notMem (mt mem_Ioi.mp h)]
    exact mul_nonneg (exp_pos _).le (ray_nonneg _ _)

def blend (l m p : ℝ) (t : ℝ) := p * ray l t + (1-p) * ray m t

theorem blend_bound {l m p : ℝ} (hlm : l ≤ m) (hp : 1/2 ≤ p) (hp' : p ≤ 1)
    (t : ℝ) : ray l t ≤ 2 * blend l m p t ∧ blend l m p t ≤ ray l t := by
  have hm : ray m t ≤ ray l t := by
    by_cases ht : 0 < t
    · simp only [ray, indicator_of_mem (mem_Ioi.mpr ht)]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hlm) ht.le)
    · simp [ray, ht]
  unfold blend
  have hq := sub_nonneg.mpr hp'
  constructor
  · nlinarith [mul_nonneg hq (ray_nonneg m t), mul_le_mul_of_nonneg_right hp (ray_nonneg l t)]
  · nlinarith [mul_le_mul_of_nonneg_left hm hq]

theorem kernel_exists {l m : ℝ} (hl : 0 < l) (hl' : l < 5/4)
    (hm : 2 ≤ m) (hm' : m ≤ 8/3) :
    ∃ f : ℝ → ℝ, Weighted 0 f ∧ (∀ t, 0 ≤ f t) ∧
      (∀ t u : ℝ, 0 ≤ u → f (t-u) ≤ 2 * exp (l*u) * f t) ∧
      ∀ s : ℝ, 0 ≤ s → lap f s = (s+2)/((s+l)*(s+m)) := by
  let p := (2-l)/(m-l)
  have hd : 0 < m-l := by linarith
  have hp : 1/2 ≤ p := (le_div_iff₀ hd).mpr (by linarith)
  have hp' : p ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hm0 : 0 < m := by linarith
  have h₁ := (ray_weighted hl).scale p
  have h₂ := (ray_weighted hm0).scale (1-p)
  have hb := blend_bound (show l ≤ m by linarith) hp hp'
  refine ⟨blend l m p, h₁.add h₂, fun t => by linarith [(hb t).1, ray_nonneg l t], ?_, ?_⟩
  · intro t u hu
    calc
      _ ≤ ray l (t-u) := (hb _).2
      _ ≤ exp (l*u) * ray l t := ray_shift hu t
      _ ≤ exp (l*u) * (2 * blend l m p t) := mul_le_mul_of_nonneg_left (hb t).1 (exp_pos _).le
      _ = _ := by ring
  · intro s hs
    unfold blend
    rw [h₁.lap_add h₂ (neg_nonpos.mpr hs), lap_scale, lap_scale, ray_lap hl hs, ray_lap hm0 hs]
    have hsl : 0 < s+l := by linarith
    have hsm : 0 < s+m := by linarith
    unfold p
    field_simp
    ring

theorem positive {l : ℝ} {η f : ℝ → ℝ} (hl : l < 5/4)
    (hw : Weighted (3/2) η) (hn : wnorm (3/2) η ≤ 1/2)
    (hf : ∀ t, 0 ≤ f t) (hshift : ∀ t u : ℝ, 0 ≤ u → f (t-u) ≤ 2 * exp (l*u) * f t)
    (t : ℝ) : 0 ≤ f t + conv η f t := by
  have hle : l ≤ 3/2 := by linarith
  have hb : |conv η f t| ≤ wnorm l η * (2 * f t) := by
    rw [wnorm, ← integral_mul_const, ← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le ((hw.lower hle).int.abs.mul_const _)
    filter_upwards with u
    by_cases hu : u < 0
    · simp [hw.neg u hu, tilt]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf _), tilt, abs_mul, abs_of_pos (exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (hshift t u (le_of_not_gt hu)) (abs_nonneg (η u))).trans_eq
      (by ring)
  have hsmall := (hw.norm_mono hle).trans hn
  linarith [(abs_le.mp hb).1, mul_le_mul_of_nonneg_right hsmall (hf t)]

end Elephant.Kernel
