import IVEvent

namespace Inverse

private theorem split_moment {A B C F : ℝ → ℝ}
    (ha : Continuous A) (hb : Continuous B) (hc : Continuous C) (hf : Continuous F) :
    (∫ t in (0:ℝ)..1, ((1-t)*(B t - A t) + t*(F t - C t))) =
      second B - second A + (first F - first C) := by
  have hw : Continuous (fun t : ℝ => 1 - t) := continuous_const.sub continuous_id
  rw [intervalIntegral.integral_add]
  · simp only [mul_sub]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub]
    · rfl
    · exact (continuous_id.mul hf).intervalIntegrable 0 1
    · exact (continuous_id.mul hc).intervalIntegrable 0 1
    · exact (hw.mul hb).intervalIntegrable 0 1
    · exact (hw.mul ha).intervalIntegrable 0 1
  · exact (hw.mul (hb.sub ha)).intervalIntegrable 0 1
  · exact (continuous_id.mul (hf.sub hc)).intervalIntegrable 0 1

theorem paired_moments {A B C F : ℝ → ℝ}
    (ha : Continuous A) (hb : Continuous B) (hc : Continuous C) (hf : Continuous F)
    {s₁ s₂ : ℝ}
    (h1 : s₁ = ∫ t in (0:ℝ)..1, ((1-t)*(B t - A t) + t*(F t - C t)))
    (h2 : s₂ = ∫ t in (0:ℝ)..1, ((1-t)*(C t - A t) + t*(F t - B t))) :
    s₁ = 1 - first C - (1/2 - second B) - (second A + (1/2-first F)) ∧
    s₂ = second C + (1/2 - first B) - (second A + (1/2-first F)) := by
  rw [h1, h2, split_moment ha hb hc hf, split_moment ha hc hb hf]
  constructor <;> ring

private theorem weighted_range {q w : ℝ → ℝ} (hc : Continuous q)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, q t ∈ Set.Icc (0:ℝ) 1)
    (hw : Continuous w) (hn : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ w t)
    (hm : (∫ t in (0:ℝ)..1, w t) = 1/2) :
    0 ≤ (∫ t in (0:ℝ)..1, w t * q t) ∧ (∫ t in (0:ℝ)..1, w t * q t) ≤ 1/2 := by
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one fun t ht =>
      mul_nonneg (hn t ht) (h t ht).1
  · refine le_trans ?_ hm.le
    exact intervalIntegral.integral_mono_on zero_le_one
      ((hw.mul hc).intervalIntegrable 0 1) (hw.intervalIntegrable 0 1) fun t ht =>
        mul_le_of_le_one_right (hn t ht) (h t ht).2

theorem moments_range {q : ℝ → ℝ} (hc : Continuous q)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, q t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ first q ∧ first q ≤ 1/2 ∧ 0 ≤ second q ∧ second q ≤ 1/2 := by
  have hreflect : (∫ t in (0:ℝ)..1, 1 - t) = ∫ t in (0:ℝ)..1, t := by
    simpa only [sub_self, sub_zero] using
      intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (fun t : ℝ => t) 1
  have hmass : (∫ t in (0:ℝ)..1, t) = 1/2 := by
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const, smul_eq_mul] at hreflect
    · linarith
    · exact intervalIntegrable_const
    · exact continuous_id.intervalIntegrable 0 1
  have hfirst := weighted_range hc h (w := fun t => t) continuous_id (fun _ ht => ht.1) hmass
  exact ⟨hfirst.1, hfirst.2, weighted_range hc h (w := fun t => 1 - t)
    (continuous_const.sub continuous_id) (fun _ ht => sub_nonneg.mpr ht.2)
    (hreflect.trans hmass)⟩

end Inverse

#print axioms Inverse.paired_moments
#print axioms Inverse.moments_range
