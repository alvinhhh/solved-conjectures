import IVEvent
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

namespace Inverse

private theorem quadratic_integral (a b z : ℝ) :
    (∫ t in (0:ℝ)..1, (t-z) * (a*t^2 + b*t)) =
      a * (1/4 - z/3) + b * (1/3 - z/2) := by
  let F := fun t : ℝ => (a/4)*t^4 + ((b-z*a)/3)*t^3 - (z*b/2)*t^2
  have hd (x : ℝ) : HasDerivAt F ((x-z) * (a*x^2 + b*x)) x := by
    have h := hasDerivAt_id' x
    convert ((((h.pow 4).const_mul (a/4)).add
      ((h.pow 3).const_mul ((b-z*a)/3))).sub ((h.pow 2).const_mul (z*b/2))) using 1
    norm_num
    ring
  have hi : Continuous (fun t : ℝ => (t-z) * (a*t^2 + b*t)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hi.intervalIntegrable 0 1)]
  unfold F
  ring

private theorem cross_moments {q h : ℝ → ℝ} {z : ℝ} (hc : Continuous q)
    (hx : Cross q h z) (a b : ℝ) (he : ∀ t, h t = a*t^2 + b*t) :
    a * (1/4 - z/3) + b * (1/3 - z/2) ≤ (1-z) * first q - z * second q := by
  have h₁ : Continuous (fun t : ℝ => (1-z) * (t * q t)) := by fun_prop
  have h₂ : Continuous (fun t : ℝ => z * ((1-t) * q t)) := by fun_prop
  have hp : Continuous (fun t : ℝ => (t-z) * (a*t^2 + b*t)) := by fun_prop
  rw [← quadratic_integral, first, second, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (h₁.intervalIntegrable 0 1) (h₂.intervalIntegrable 0 1)]
  apply intervalIntegral.integral_mono_on zero_le_one (hp.intervalIntegrable 0 1)
    ((h₁.sub h₂).intervalIntegrable 0 1)
  intro t ht
  have hxt := hx t ht
  rw [he] at hxt
  simp only [Pi.sub_apply]
  linarith only [hxt]

theorem small_moment {q : ℝ → ℝ} (hc : Continuous q)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, q t ∈ Set.Icc (0:ℝ) 1)
    (hcross : ∀ {z c : ℝ}, z ∈ Set.Ioo (0:ℝ) 1 → c ∈ Set.Icc (0:ℝ) 1 →
      (q z = c*z^2 → Cross q (fun t => c*t^2) z) ∧
      (q z = z^2+c*z*(1-z) → Cross q (fun t => t^2+c*t*(1-t)) z))
    (hq : q (1/2) ≤ 1/2) :
    min (2 * second q) (1/6) ≤ first q - second q
    := by
  by_cases hh : 1/4 ≤ q (1/2)
  · let c := 4*q (1/2) - 1
    have hcm : c ∈ Set.Icc (0:ℝ) 1 := by
      unfold c
      constructor <;> linarith
    have hx := (hcross (z := 1/2) (by constructor <;> norm_num) hcm).2
      (by unfold c; ring)
    have hw := cross_moments hc hx (1-c) c (by intro t; ring)
    exact (min_le_right _ _).trans (by linarith only [hw])
  by_cases ht : q (3/4) ≤ 9/16
  · let c := 16*q (3/4)/9
    have hcm : c ∈ Set.Icc (0:ℝ) 1 := by
      have h0 := (hb (3/4) (by constructor <;> norm_num)).1
      unfold c
      constructor <;> linarith
    have hx := (hcross (z := 3/4) (by constructor <;> norm_num) hcm).1
      (by unfold c; ring)
    have hw := cross_moments hc hx c 0 (by intro t; ring)
    exact (min_le_left _ _).trans (by linarith only [hw])
  -- The intermediate crossing gives a weighted average of the two bounds.
  have hf : Continuous (fun t : ℝ => q t - t^2) := by fun_prop
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc (show (1/2:ℝ) ≤ 3/4 by norm_num)
    hf.continuousOn (show (0:ℝ) ∈ Set.Icc (q (1/2) - (1/2)^2) (q (3/4) - (3/4)^2)
      by constructor <;> linarith)
  have hzo : z ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> linarith [hz.1, hz.2]
  have hx := (hcross hzo (c := 1) (by constructor <;> norm_num)).1
    (by rw [one_mul]; exact sub_eq_zero.mp he)
  have hw := cross_moments hc hx 1 0 (by intro t; ring)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hzo.2)
  have hleft := mul_le_mul_of_nonneg_left (min_le_left (2 * second q) (1/6))
    (show 0 ≤ z - 1/2 by linarith [hz.1])
  have hright := mul_le_mul_of_nonneg_left (min_le_right (2 * second q) (1/6))
    (show 0 ≤ 3/2 - 2*z by linarith [hz.2])
  linarith only [hw, hleft, hright]

end Inverse

#print axioms Inverse.small_moment
