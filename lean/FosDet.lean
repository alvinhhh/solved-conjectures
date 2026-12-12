import FosControl
import FosMid
import FosMoment
import FosQuota

/-! A uniform expansion for a single voter after integrating against a quota density. -/

namespace Fos
open MeasureTheory Finset SSI
noncomputable section
variable {α : Type} [DecidableEq α] [Fintype α]

private theorem tilt_bound (w : α → ℝ) (i : α) (b : ℝ) (hb : 1 ≤ b)
    (hw : ∀ i, 0 ≤ w i) (h1 : W w univ = 1) (hcap : ∀ i, b^2 * w i ≤ 2)
    (h d e : ℝ → ℝ) (C : ℝ) (hh : QuotaTest h d e C)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    b^5 * |tiltQuota w i h t -
      localPower (w i) (∑ j, (w j)^2) (h t) (d t) (e t) t| ≤ 400*C := by
  let U := univ.erase i
  have hwU : W w U + w i = 1 := (sum_erase_add _ w (mem_univ i)).trans h1
  have hQ : b^2 * ∑ j ∈ U, (w j)^2 ≤ 2 := by
    calc
      _ = ∑ j ∈ U, b^2 * (w j)^2 := mul_sum _ _ _
      _ ≤ ∑ j ∈ U, 2*w j := by
        refine sum_le_sum fun j _ => ?_
        rw [sq (w j), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hcap j) (hw j)
      _ = 2 * W w U := (mul_sum _ _ _).symm
      _ ≤ 2 := by linarith only [hwU, hw i]
  have hQe : (∑ j, (w j)^2) = (∑ j ∈ U, (w j)^2) + (w i)^2 :=
    (sum_erase_add _ (fun j => (w j)^2) (mem_univ i)).symm
  have hm := moments w U t ht
  rw [hQe]
  refine finite_control U.powerset (mass U (fun _ => t))
    (fun S => W w S - t*W w U) (fun S => ∫ q in W w S..(W w S + w i), h q)
    t (w i) (∑ j ∈ U, (w j)^2) b C (h t) (d t) (e t) ht (hw i)
    (sum_nonneg fun j _ => sq_nonneg _) hb (hcap i) hQ hh.pos.le (hh.bound t ht)
    (fun S _ => mass_nonneg (fun _ => t) (fun _ => ht) U S)
    (mass_sum _ _) hm.1 hm.2.1 hm.2.2 ?_
  intro S hS
  have hx : 0 ≤ W w S := sum_nonneg fun j _ => hw j
  have hxw : W w S + w i ≤ 1 := by
    have hSU : W w S ≤ W w U :=
      sum_le_sum_of_subset_of_nonneg (mem_powerset.mp hS) fun j _ _ => hw j
    exact (add_le_add_left hSU _).trans hwU.le
  have he : W w S - t*W w U + (1/2-t)*w i = W w S + w i/2 - t := by
    rw [show W w U = 1 - w i by linarith only [hwU]]
    ring
  dsimp only
  rw [he]
  exact midpoint_bound h d e C hh (W w S) (w i) t hx (hw i) hxw ht

private theorem power_integral (w Q : ℝ) (h d e : ℝ → ℝ) (C : ℝ)
    (hh : QuotaTest h d e C) :
    IntervalIntegrable (fun t => localPower w Q (h t) (d t) (e t) t) volume 0 1 ∧
    (∫ t in (0:ℝ)..1, localPower w Q (h t) (d t) (e t) t) = w + w^2 - w*Q := by
  have hi := (hh.continuous.intervalIntegrable 0 1 (μ := volume)).const_mul w
  have hj : IntervalIntegrable (fun t => w^2*((1/2-t)*d t)) volume 0 1 :=
    (continuous_const.mul ((continuous_const.sub continuous_id').mul hh.first)).intervalIntegrable _ _
  have hk : IntervalIntegrable (fun t => w*Q*(t*(1-t)*e t/2)) volume 0 1 :=
    (continuous_const.mul (((continuous_id'.mul (continuous_const.sub continuous_id')).mul
      hh.second).div_const _)).intervalIntegrable _ _
  exact ⟨(hi.add hj).add hk, by
    unfold localPower
    rw [intervalIntegral.integral_add (hi.add hj) hk, intervalIntegral.integral_add hi hj,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hh.norm, hh.linear, hh.quadratic]
    ring⟩

/-- The integrated approximation has absolute error at most 400 C / n^(5/2). -/
theorem integrated_power (w : α → ℝ) (i : α) (b : ℝ) (hb : 1 ≤ b)
    (hw : ∀ i, 0 ≤ w i) (h1 : W w univ = 1) (hcap : ∀ i, b^2 * w i ≤ 2)
    (h d e : ℝ → ℝ) (C : ℝ) (hh : QuotaTest h d e C) :
    b^5 * |(∫ q in (0:ℝ)..1, h q * phi (V false w q) i) -
      (w i + (w i)^2 - w i * ∑ j, (w j)^2)| ≤ 400*C := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hi := (continuous_tiltQuota w i h).intervalIntegrable 0 1 (μ := volume)
  obtain ⟨hj,hj'⟩ := power_integral (w i) (∑ j, (w j)^2) h d e C hh
  rw [quota_integral w hw h1 i h hh.continuous, ← hj', ← intervalIntegral.integral_sub hi hj,
    mul_comm, ← le_div_iff₀ (pow_pos hb0 5)]
  let f := fun t => tiltQuota w i h t -
    localPower (w i) (∑ j, (w j)^2) (h t) (d t) (e t) t
  have H (t : ℝ) (ht : t ∈ Set.uIoc (0:ℝ) 1) : ‖f t‖ ≤ 400*C/b^5 := by
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [Real.norm_eq_abs, le_div_iff₀ (pow_pos hb0 5), mul_comm]
    exact tilt_bound w i b hb hw h1 hcap h d e C hh t ⟨ht.1.le, ht.2⟩
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const H

/-- Only the upper estimate is needed for the signed median bias. -/
theorem deterministic (w : α → ℝ) (i : α) (n b : ℝ)
    (hb : 1 ≤ b) (hbs : b^2 = n)
    (hw : ∀ i, 0 ≤ w i) (h1 : W w univ = 1) (hcap : ∀ i, n*w i ≤ 2)
    (hQ : 1/n ≤ ∑ j, (w j)^2)
    (h d e : ℝ → ℝ) (C : ℝ) (hh : QuotaTest h d e C) :
    n^2 * ((∫ q in (0:ℝ)..1, h q * phi (V false w q) i) -
      (w i + (w i)^2 - w i/n)) ≤ 400*C/b := by
  subst n
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have H := integrated_power w i b hb hw h1 hcap h d e C hh
  have he : w i / b^2 ≤ w i * ∑ j, (w j)^2 := by
    simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left hQ (hw i)
  rw [le_div_iff₀ hb0]
  calc
    _ = b^5 * ((∫ q in (0:ℝ)..1, h q * phi (V false w q) i) -
      (w i + (w i)^2 - w i/b^2)) := by ring
    _ ≤ _ := le_trans (mul_le_mul_of_nonneg_left
        ((sub_le_sub_left (sub_le_sub_left he _) _).trans (le_abs_self _))
        (pow_pos hb0 5).le) H

end
end Fos

#print axioms Fos.integrated_power
#print axioms Fos.deterministic
