import FosBeta
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! Moments of a bounded random variable with a binomial rank tail. -/

namespace Fos
open MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω]

/-- Integrate a weight on the region below the observation, first in the
threshold coordinate and then in the sample coordinate. -/
private theorem weighted_tail (P : Measure Ω) [IsProbabilityMeasure P]
    (n k : ℕ) (z : Ω → ℝ) (hz : Measurable z)
    (hb : ∀ᵐ i ∂P, z i ∈ Set.Icc (0:ℝ) 1)
    (ht : ∀ t ∈ Set.Icc (0:ℝ) 1, P.real {i | t < z i} = rankPoly n k t)
    (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ i, (∫ t in (0:ℝ)..z i, g t) ∂P) =
      ∫ t in (0:ℝ)..1, g t * rankPoly n k t := by
  let F (i : Ω) (t : ℝ) := (Set.Iio (z i)).indicator g t
  have hm : MeasurableSet {p : Ω × ℝ | p.2 < z p.1} :=
    measurableSet_lt measurable_snd (hz.comp measurable_fst)
  have hF : Integrable (Function.uncurry F) (P.prod (volume.restrict (Set.Ioc (0:ℝ) 1))) := by
    have hi : Integrable g (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
      (hg.intervalIntegrable 0 1).1
    have he : Function.uncurry F =
        {p : Ω × ℝ | p.2 < z p.1}.indicator (fun p => g p.2) := by
      funext p
      by_cases h : p.2 < z p.1 <;> simp [F,Function.uncurry,Set.indicator,h]
    rw [he]
    exact (hi.comp_snd P).indicator hm
  rw [intervalIntegral.integral_of_le zero_le_one]
  calc
    _ = ∫ i, (∫ t in Set.Ioc (0:ℝ) 1, F i t) ∂P := by
      apply integral_congr_ae
      filter_upwards [hb] with i hi
      have hset : Set.Iio (z i) ∩ Set.Ioc (0:ℝ) 1 = Set.Ioo (0:ℝ) (z i) := by
        ext t
        exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.le.trans hi.2⟩⟩
      unfold F
      rw [intervalIntegral.integral_of_le hi.1, integral_Ioc_eq_integral_Ioo,
        integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, hset]
    _ = ∫ t in Set.Ioc (0:ℝ) 1, ∫ i, F i t ∂P := integral_integral_swap hF
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t h
      have he : (fun i => F i t) = {i | t < z i}.indicator (fun _ => g t) := by
        funext i
        by_cases hi : t < z i <;> simp [F,Set.indicator,hi]
      change (∫ i, F i t ∂P) = g t * rankPoly n k t
      rw [he, integral_indicator_const _ (measurableSet_lt (measurable_const (a := t)) hz),
        smul_eq_mul, ht t ⟨h.1.le,h.2⟩, mul_comm]

private theorem integral_twice (b : ℝ) : (∫ t in (0:ℝ)..b, 2*t) = b^2 := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
    simpa using hasDerivAt_pow 2 x
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := b) (f' := fun t => 2*t) (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  simpa using he

theorem median_moments (P : Measure Ω) [IsProbabilityMeasure P] (n k : ℕ)
    (hn : 0 < n) (hk : 2*k = n) (z : Ω → ℝ) (hz : Measurable z)
    (hb : ∀ᵐ i ∂P, z i ∈ Set.Icc (0:ℝ) 1)
    (ht : ∀ t ∈ Set.Icc (0:ℝ) 1, P.real {i | t < z i} = rankPoly n k t) :
    (∫ i, z i ∂P) = (n:ℝ)/(2*(n+1)) ∧ (∫ i, (z i-1/2)^2 ∂P) ≤ 1/(n:ℝ) := by
  have hkn : k ≤ n := by omega
  have hkr : 2*(k:ℝ) = n := by exact_mod_cast hk
  have hm := weighted_tail P n k z hz hb ht (fun _ => 1) continuous_const
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one,one_mul,
    rankPoly_mean n k hkn] at hm
  have hs := weighted_tail P n k z hz hb ht (fun t => 2*t) (by fun_prop)
  simp only [integral_twice, rankPoly_second n k hkn] at hs
  constructor
  · rw [hm, ← hkr, mul_div_mul_left _ _ (show (2:ℝ) ≠ 0 by norm_num)]
  have hz₁ : Integrable z P := by
    refine (integrable_const (1:ℝ)).mono' hz.aestronglyMeasurable ?_
    filter_upwards [hb] with i hi
    rw [Real.norm_eq_abs, abs_of_nonneg hi.1]
    exact hi.2
  have hz₂ : Integrable (fun i => (z i)^2) P := by
    refine (integrable_const (1:ℝ)).mono' (hz.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hb] with i hi
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ hi.1 hi.2
  have hsub : Integrable (fun i => (z i)^2 - z i) P := hz₂.sub hz₁
  have he (i : Ω) : (z i - 1/2)^2 = (z i)^2 - z i + 1/4 := by ring
  calc
    _ = 1/(4*((n:ℝ)+1)) := by
      simp_rw [he]
      rw [integral_add hsub (integrable_const ((1:ℝ)/4)), integral_sub hz₂ hz₁,
        integral_const, probReal_univ, one_smul, hm, hs, ← hkr]
      field_simp
      ring
    _ ≤ _ := one_div_le_one_div_of_le (by exact_mod_cast hn)
      (by linarith [Nat.cast_nonneg (α := ℝ) n])

end Fos

#print axioms Fos.median_moments
