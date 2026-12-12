import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform control of the Taylor error using a fourth central moment. -/

namespace Fos
open Finset
noncomputable section

/-- Main term of the tilted expectation, before integration in t. -/
def localPower (w Q h d e t : ℝ) : ℝ :=
  w*h + w^2*((1/2-t)*d) + w*Q*(t*(1-t)*e/2)

private theorem cube_le_four (x y : ℝ) (hy : |y| ≤ 2) :
    |x+y|^3 ≤ 64 + 8*x^4 := by
  by_cases h : |x| ≤ 2
  · have hu : |x+y| ≤ 4 := (abs_add_le x y).trans (by linarith only [h,hy])
    exact (pow_le_pow_left₀ (abs_nonneg _) hu 3).trans (by nlinarith [sq_nonneg (x^2)])
  · have hu : |x+y| ≤ 2*|x| := (abs_add_le x y).trans (by linarith only [h,hy])
    have hpow : |x|^3 ≤ |x|^4 := pow_le_pow_right₀ (by linarith only [h]) (by decide)
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul, sq_abs] at hpow
    refine (pow_le_pow_left₀ (abs_nonneg _) hu 3).trans ?_
    rw [mul_pow]
    linarith only [hpow]

private theorem single_error (b w c C z y : ℝ) (hb : 1 ≤ b) (hw : 0 ≤ w)
    (hw' : b^2*w ≤ 2) (hc : |c| ≤ w) (hC : 0 ≤ C)
    (hy : |y| ≤ C*w*(w^2 + |z+c|^3)) :
    b^5 * |y| ≤ 2*C*(68 + 8*b^4*z^4) := by
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hbw : b*w ≤ 2 :=
    (mul_le_mul_of_nonneg_right (show b ≤ b^2 by nlinarith only [hb]) hw).trans hw'
  have hbc : |b*c| ≤ 2 := by
    rw [abs_mul, abs_of_pos hb0]
    exact (mul_le_mul_of_nonneg_left hc hb0.le).trans hbw
  have hw2 : b^3*w^2 ≤ 4 := by
    calc
      _ = (b*w)*(b^2*w) := by ring
      _ ≤ 2*2 := mul_le_mul hbw hw' (by positivity) (by norm_num)
      _ = 4 := by norm_num
  have hz := cube_le_four (b*z) (b*c) hbc
  rw [← mul_add, abs_mul, abs_of_pos hb0, mul_pow, mul_pow] at hz
  calc
    _ ≤ b^5 * (C*w*(w^2+|z+c|^3)) := mul_le_mul_of_nonneg_left hy (by positivity)
    _ = (b^2*w)*C*(b^3*w^2+b^3*|z+c|^3) := by ring
    _ ≤ 2*C*(68 + 8*b^4*z^4) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hw' hC)
        (by linarith only [hz,hw2]) (by positivity) (by positivity)

variable {ι : Type}

/-- Predecessor probabilities need only their first, second and fourth central moments. -/
theorem finite_control (s : Finset ι) (M Z F : ι → ℝ) (t w Q b C h d e : ℝ)
    (ht : 0 ≤ t ∧ t ≤ 1) (hw : 0 ≤ w) (hQ : 0 ≤ Q)
    (hb : 1 ≤ b) (hw' : b^2*w ≤ 2) (hQ' : b^2*Q ≤ 2)
    (hC : 0 ≤ C) (he : |e| ≤ C)
    (hM : ∀ i ∈ s, 0 ≤ M i) (h0 : ∑ i ∈ s, M i = 1)
    (h1 : ∑ i ∈ s, M i * Z i = 0)
    (h2 : ∑ i ∈ s, M i * (Z i)^2 = t*(1-t)*Q)
    (h4 : ∑ i ∈ s, M i * (Z i)^4 ≤ 3*Q^2)
    (hF : ∀ i ∈ s, let z := Z i + (1/2-t)*w;
       |F i - w*(h + d*z + e/2*z^2)| ≤ C*w*(w^2+|z|^3)) :
    b^5 * |(∑ i ∈ s, M i * F i) - localPower w (Q+w^2) h d e t| ≤ 400*C := by
  let c := (1/2-t)*w
  let P := fun i => w*(h+d*(Z i+c)+e/2*(Z i+c)^2)
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hc : |c| ≤ w := by
    rw [show c = (1/2-t)*w from rfl,abs_mul,abs_of_nonneg hw]
    exact mul_le_of_le_one_left hw (abs_le.mpr (by constructor <;> linarith only [ht.1,ht.2]))
  have hsum : b^4 * ∑ i ∈ s, M i * (Z i)^4 ≤ 12 := by
    calc
      _ ≤ b^4 * (3*Q^2) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 3*(b^2*Q)^2 := by ring
      _ ≤ 3*(2:ℝ)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hQ' 2)
        (by norm_num)
      _ = 12 := by norm_num
  have hbase :
      b^5 * |(∑ i ∈ s, M i * F i) - ∑ i ∈ s, M i * P i| ≤ 328*C := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ b^5 * ∑ i ∈ s, |M i * F i - M i * P i| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ ∑ i ∈ s, 2*C*(68*M i + 8*b^4*(M i*(Z i)^4)) := by
        rw [mul_sum]
        apply sum_le_sum
        intro i hi
        have hpt := single_error b w c C (Z i) (F i - P i) hb hw hw' hc hC (hF i hi)
        rw [← mul_sub, abs_mul, abs_of_nonneg (hM i hi)]
        calc
          _ = M i * (b^5 * |F i-P i|) := by ring
          _ ≤ M i * (2*C*(68 + 8*b^4*(Z i)^4)) := mul_le_mul_of_nonneg_left hpt (hM i hi)
          _ = _ := by ring
      _ ≤ 328*C := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, h0]
        have he' := mul_le_mul_of_nonneg_left hsum hC
        linarith only [he']
  have hmean : (∑ i ∈ s, M i * P i) =
      localPower w (Q+w^2) h d e t + w*(e/2)*(c^2-t*(1-t)*w^2) := by
    calc
      _ = ∑ i ∈ s, ((w*(h+d*c+e/2*c^2)) * M i +
          (w*(d+e*c)) * (M i * Z i) + (w*e/2) * (M i * (Z i)^2)) := by
        apply sum_congr rfl
        intro i _
        unfold P
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, h0, h1, h2]
        unfold localPower c
        ring
  have hrem : b^5 * |w*(e/2)*(c^2-t*(1-t)*w^2)| ≤ 8*C := by
    have hbw : b*w ≤ 2 :=
      (mul_le_mul_of_nonneg_right (show b ≤ b^2 by nlinarith only [hb]) hw).trans hw'
    have hc' : |c^2-t*(1-t)*w^2| ≤ 2*w^2 := by
      have hc2 := pow_le_pow_left₀ (abs_nonneg _) hc 2
      rw [sq_abs] at hc2
      have htn : 0 ≤ t*(1-t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
      have htu : t*(1-t) ≤ 1 := by nlinarith only [sq_nonneg (t-1/2)]
      have hu := mul_le_mul_of_nonneg_right htu (sq_nonneg w)
      have hl := mul_nonneg htn (sq_nonneg w)
      exact abs_le.mpr (by constructor <;> linarith only [hc2, sq_nonneg c, sq_nonneg w, hu, hl])
    rw [abs_mul, abs_mul, abs_of_nonneg hw, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      _ ≤ b^5 * (w*(C/2)*(2*w^2)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he (by norm_num)) hw)
          hc' (abs_nonneg _) (by positivity)) (by positivity)
      _ = (b^2*w)^2*(b*w)*C := by ring
      _ ≤ (2:ℝ)^2*2*C := mul_le_mul_of_nonneg_right (mul_le_mul
        (pow_le_pow_left₀ (by positivity) hw' 2) hbw (by positivity) (by positivity)) hC
      _ = 8*C := by ring
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (∑ i ∈ s, M i * P i) _)
    (show 0 ≤ b^5 by positivity)).trans ?_
  rw [mul_add]
  have ht' := congrArg (fun q => b^5 * |q - localPower w (Q+w^2) h d e t|) hmean
  simp only [add_sub_cancel_left] at ht'
  exact (add_le_add hbase (ht'.trans_le hrem)).trans (by linarith only [hC])

end
end Fos

#print axioms Fos.finite_control
