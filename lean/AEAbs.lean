import AEIntegral
import AEPower
import AEDefs

namespace AERound
open Inverse

private theorem low_bound {q : ℝ → ℝ} (h : Event q) (hm : q (1/2) ≤ 1/2)
    (a b k : ℕ) (ha : a < k) (w : ℝ → ℝ) (hw : Continuous w)
    (hl : ∀ t ∈ Set.Icc (0:ℝ) 1, t*(1-t)*(t^a*(1-t)^b) ≤ w t) :
    (∫ t in (0:ℝ)..1, (t^a*(1-t)^b)*q t) ≤
      factor k * (∫ t in (0:ℝ)..1, w t * deriv q t) := by
  refine (round_low h.differentiable h.cont_deriv (fun _ ht => h.range01 ht)
    h.monotoneOn (fun _ ht => h.variance ht) (fun _ ht => h.deriv_nonneg ht)
    hm a b w hw hl).trans ?_
  apply mul_le_mul_of_nonneg_right
  · exact add_le_add_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.succ_le_of_lt ha))
      (by norm_num : (0:ℝ) ≤ 2)) 2
  · apply intervalIntegral.integral_nonneg zero_le_one
    intro t ht
    have ht0 := ht.1
    have ht1 := sub_nonneg.mpr ht.2
    exact mul_nonneg (le_trans (by positivity) (hl t ht)) (h.deriv_nonneg ht)

private theorem reflect_unit (f : ℝ → ℝ) :
    (∫ t in (0:ℝ)..1, f (1-t)) = ∫ t in (0:ℝ)..1, f t := by
  simpa only [sub_self, sub_zero] using
    (intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) f 1)

private theorem dual_deriv {q : ℝ → ℝ} (h : Event q) :
    deriv (fun t => 1 - q (1-t)) = fun t => deriv q (1-t) := by
  funext t
  have hd : HasDerivAt (fun u => 1 - q (1-u)) (-(deriv q (1-t) * (-1))) t :=
    ((h.differentiable (1-t)).hasDerivAt.comp t
      ((hasDerivAt_id' t).const_sub (1:ℝ))).const_sub (1:ℝ)
  rw [hd.deriv]
  ring

theorem round_abs {q : ℝ → ℝ} (h : Event q) (a b k : ℕ) (ha : a < k) (hb : b < k)
    (w : ℝ → ℝ) (hw : Continuous w)
    (hl : ∀ t ∈ Set.Icc (0:ℝ) 1, t*(1-t)*(t^a*(1-t)^b) ≤ w t) :
    (∫ t in (0:ℝ)..1, (t^a*(1-t)^b)*|q t - (if 1/2 < q (1/2) then 1 else 0)|) ≤
      factor k * (∫ t in (0:ℝ)..1, w t * deriv q t) := by
  by_cases hm : 1/2 < q (1/2)
  · have hd : 1 - q (1 - 1/2) ≤ 1/2 := by
      rw [show (1:ℝ) - 1/2 = 1/2 by norm_num]
      linarith only [hm]
    have hl' : ∀ t ∈ Set.Icc (0:ℝ) 1, t*(1-t)*(t^b*(1-t)^a) ≤ w (1-t) := by
      intro t ht
      have he := hl (1-t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
      rw [sub_sub_cancel, mul_comm (1-t) t, mul_comm ((1-t)^a)] at he
      exact he
    have H := low_bound h.dual hd b a k hb (fun t => w (1-t)) (by fun_prop) hl'
    rw [dual_deriv h, reflect_unit (fun t => w t * deriv q t)] at H
    rw [ite_eq_left hm, ← reflect_unit (fun t => (t^a*(1-t)^b)*|q t - 1|)]
    refine le_of_eq_of_le ?_ H
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    have hq := h.range01 (t := 1-t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    dsimp only
    rw [sub_sub_cancel, mul_comm ((1-t)^a), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hq.2)]
  · refine le_of_eq_of_le ?_ (low_bound h (le_of_not_gt hm) a b k ha w hw hl)
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    dsimp only
    rw [ite_eq_right hm, sub_zero, abs_of_nonneg (h.range01 ht).1]

end AERound

#print axioms AERound.round_abs
