import YangDecay
import YangRise
import YangStationary
import YangRange
import YangAttain
import YangPairs

open Set Filter Topology
noncomputable section
namespace YangSharp

/-- Yang's equation (2.8), after substituting z = (1-x)/(1+x). -/
theorem root_identity {x p : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (he : critical p x = 0) :
    decay ((1-x)/(1+x)) = rise (p-1) x := by
  obtain ⟨h₀, h₁⟩ := hx
  have hx' : 0 < 1 - x := by linarith
  have hx'' : 0 < 1 + x := by positivity
  have hs : 1 + ((1-x)/(1+x))^2 = 2 * (x^2+1)/(1+x)^2 := by
    field_simp
    ring
  have hpow : x ^ p = x ^ (p-1) * x := by
    rw [Real.rpow_sub_one h₀.ne', div_mul_cancel₀ _ h₀.ne']
  have hA : Real.arsinh ((1-x)/(1+x)) =
      Real.sqrt 2 * (1-x) / ((x+1) * Real.sqrt (x^2+1)) *
        ((x^p+1)/(x^(p-1)+1)) := by
    unfold critical at he
    rw [show (x-1)/(x+1) = -((1-x)/(1+x)) by
      rw [← neg_div, neg_sub, add_comm x 1], Real.arsinh_neg, ← neg_sub 1 x,
      mul_neg, neg_div, neg_mul, sub_neg_eq_add] at he
    linarith
  rw [decay, rise, hs, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
    Real.sqrt_sq hx''.le, hA, hpow]
  have hp : 0 < x ^ (p-1) := Real.rpow_pos_of_pos h₀ _
  rw [add_comm x 1]
  field_simp
  ring_nf
  norm_num [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  ring

private theorem no_second_root {p x y : ℝ} (hp : p ∈ Ioc 1 endpoint)
    (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) (hlt : x < y)
    (hex : critical p x = 0) (hey : critical p y = 0) : False := by
  have hr : p-1 ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hp.1, by linarith [hp.2, endpoint_bounds.2]⟩
  have hx' : 0 < 1+x := by linarith [hx.1]
  have hy' : 0 < 1+y := by linarith [hy.1]
  have h : (1-y)/(1+y) < (1-x)/(1+x) := by
    rw [div_lt_div_iff₀ hy' hx']
    linarith
  have hd := decay_anti (show (1-y)/(1+y) ∈ Ioi (0:ℝ) from div_pos (sub_pos.mpr hy.2) hy')
    (show (1-x)/(1+x) ∈ Ioi (0:ℝ) from div_pos (sub_pos.mpr hx.2) hx') h
  rw [root_identity hx hex, root_identity hy hey] at hd
  exact lt_asymm hd (rise_anti hr hx hy hlt)

/-- The root exists, is unique, and yields the sharp multiplier for the
original two-variable mean. -/
theorem yang_root {p : ℝ} (hp : p ∈ Ioc 1 endpoint) :
    ∃ x ∈ Ioo (0:ℝ) 1, critical p x = 0 ∧
      (∀ y ∈ Ioo (0:ℝ) 1, critical p y = 0 → y = x) ∧
      mean 1 x / pm p 1 x = sharp p := by
  obtain ⟨x, hx, hm, ht⟩ := attain hp.1
    ((ratio_zero_iff (zero_lt_one.trans hp.1)).mpr hp.2)
  have he := critical_of_localMax hp.1 hx ht
  refine ⟨x, hx, he, ?_, ?_⟩
  · intro y hy hey
    rcases lt_trichotomy y x with h | h | h
    · exact (no_second_root hp hy hx h hey he).elim
    · exact h
    · exact (no_second_root hp hx hy h he hey).elim
  · rw [mean_unit, pm_unit, sharp_eq hp.1.le, hm]

end YangSharp
