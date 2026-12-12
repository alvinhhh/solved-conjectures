import PlaneLaws
import PlaneExtend
import PlaneCancel

/-! Approximation by a finite binomial transform, uniform in the two sampling laws. -/

namespace SteinerTime
open Finset
noncomputable section
universe u

/-- Conditions on the cutoff for the coverage window. -/
structure Cutoff (n K : ℕ) (r : ℝ) : Prop where
  hr : 2 ≤ r
  lower : 90 ≤ K
  upper : K < n
  scale : 64 * Real.log r ≤ (K:ℝ)
  small : (8 * Real.log r / r) * (2+(K:ℝ))^2 ≤ 1
  trunc : (8 * Real.log r / r) * (10 * (2+(K:ℝ))^10) ≤ 1
  tol : 2 * ((8 * Real.log r / r) * (2+(K:ℝ))^2)^10 +
      45 * (8 * Real.log r / r) * ((2+(K:ℝ))^11 / r^9) ≤ 1/r^9

variable {α : Type u} [Fintype α] [DecidableEq α]

private theorem one_slice (Y U : Finset α → ℝ) (K k : ℕ) (a r : ℝ)
    (h : TiltData Y U r) (hcut : Cutoff (Fintype.card α) K r)
    (hk : k ≤ K+1) (ha : 0 ≤ a) (ha' : a ≤ 8 * Real.log r / r) :
    |sliceExp Y a k| ≤ 3 ∧
    |sliceExp Y a k - avg k (fun E => expPoly (a * U E))| ≤ 1/r^9 := by
  have hr : 0 < r := lt_of_lt_of_le (by norm_num) hcut.hr
  have hk' : k ≤ Fintype.card α := hk.trans hcut.upper
  have hle : 1+(k:ℝ) ≤ 2+(K:ℝ) := by
    have hkk : (k:ℝ) ≤ (K:ℝ)+1 := by exact_mod_cast hk
    linarith only [hkk]
  let A := 8 * Real.log r / r
  let B := A * (2+(K:ℝ))^2
  have hY (E : Finset α) (hE : E ∈ full α k) : |a * Y E| ≤ B := by
    rw [abs_mul, abs_of_nonneg ha]
    have h1 := h.saving_le E
    rw [(mem_powersetCard.mp hE).2] at h1
    exact mul_le_mul ha' (h1.trans (pow_le_pow_left₀ (by positivity) hle 2))
      (abs_nonneg _) (ha.trans ha')
  have hU (E : Finset α) (hE : E ∈ full α k) : |a * U E| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg ha]
    have h1 := h.trunc_le E
    rw [(mem_powersetCard.mp hE).2] at h1
    exact (mul_le_mul ha' (h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hle 10) (by norm_num))) (abs_nonneg _)
      (ha.trans ha')).trans hcut.trunc
  have he := (h.error k hk').trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle 11)
      (pow_nonneg hr.le 9))
  constructor
  · apply avg_abs_bound k hk' (fun E => Real.exp (a * Y E))
    intro E hE
    rw [abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_exp.mpr ((le_abs_self _).trans
      ((hY E hE).trans hcut.small))).trans Real.exp_one_lt_three.le
  · refine (avg_taylor k hk' Y U a B _ ha hcut.small hY hU he).trans ?_
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha' (by norm_num : (0:ℝ) ≤ 45))
      (by positivity))) hcut.tol

/-- A common error bound for both the saving and its slice average. -/
theorem approximation (D : Family α) (p r t : ℝ) (Y U : Finset α → ℝ) (K : ℕ)
    (h : TiltData Y U r) (hcut : Cutoff (Fintype.card α) K r) (hp : 0 < p)
    (ht : 0 ≤ t) (ht' : t ≤ rightEnd r)
    (hl : (Fintype.card α : ℝ) * Real.exp (-t) ≤ 5 * Real.log r)
    (hY : ∀ E, hit D E / p = (E.card : ℝ) - Y E / r) :
    ∃ c : ℕ → ℝ, (∀ h, h ≤ 90 → |c h| ≤ 2^90 * 4) ∧
      (∀ k, k ≤ 90 → |sliceExp Y (t/r) k - binEval 90 c k| ≤ 1/r^9) ∧
      |comp D p t - tilt (Fintype.card α) t c| ≤ (2^90 * 4 + 4)/r^4 := by
  have hr : 1 ≤ r := le_trans (by norm_num) hcut.hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have he : 1/r^9 ≤ 1 := one_div_le_one_div_of_le zero_lt_one
    (one_le_pow₀ hr) |>.trans (by norm_num)
  have H (k : ℕ) (hk : k ≤ K+1) := one_slice Y U K k (t/r) r h hcut hk
    (div_nonneg ht hr0.le) (div_le_div_of_nonneg_right ht' hr0.le)
  obtain ⟨c,hc⟩ := low_avg _ _ (low_expPoly U (t/r) h.low)
  have hq (k : ℕ) (hk : k ≤ K) :
      |sliceExp Y (t/r) k - binEval 90 c k| ≤ 1/r^9 := by
    rw [← hc k (hk.trans hcut.upper.le)]
    exact (H k (Nat.le_succ_of_le hk)).2
  have hb (k : ℕ) (hk : k ≤ 90) : |binEval 90 c k| ≤ 4 := by
    have hkk := hk.trans hcut.lower
    have hv := (H k (Nat.le_succ_of_le hkk)).1
    have ha := (hq k hkk).trans he
    rw [abs_sub_comm] at ha
    have hb := abs_sub_le (binEval 90 c k) (sliceExp Y (t/r) k) 0
    rw [sub_zero, sub_zero] at hb
    exact hb.trans ((add_le_add ha hv).trans (by norm_num))
  have hcoeff (j : ℕ) (hj : j ≤ 90) : |c j| ≤ 2^90 * 4 :=
    (coeff_bound 90 c 4 (by norm_num) hb j hj).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by norm_num))
  refine ⟨c,hcoeff,fun k hk => hq k (hk.trans hcut.lower),?_⟩
  exact extended D p r t Y K c _ hp hcut.hr ht hl hcut.upper hcut.scale hY
    ((le_abs_self _).trans (H (K+1) le_rfl).1) (by positivity) hcoeff hq

end
end SteinerTime

#print axioms SteinerTime.approximation
