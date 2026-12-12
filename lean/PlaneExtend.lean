import PlaneGroup
import PlaneTransfer

/-! Uniform transfer from the grouped completion sum to a finite kernel expansion. -/

namespace SteinerTime
open Finset
universe u
variable {α : Type u} [Fintype α] [DecidableEq α]

private theorem transfer_error (x r M : ℝ) (K : ℕ)
    (hr : 2 ≤ r) (hl : x ≤ 5 * Real.log r) (hbig : 64 * Real.log r ≤ (K : ℝ))
    (hM : 0 ≤ M) :
    1/r^9 * Real.exp x + (M+3)*Real.exp (4*x - (K:ℝ)*Real.log 2) ≤ (M+4)/r^4 := by
  have hr0 : 0 < r := by linarith only [hr]
  have hlog := Real.log_nonneg (show 1 ≤ r by linarith only [hr])
  have htwo : 1 / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h
    linarith only [h]
  have hp (m : ℕ) : Real.exp ((m : ℝ) * Real.log r) = r^m := by
    rw [Real.exp_nat_mul, Real.exp_log hr0]
  have hlow : Real.exp x ≤ r^5 := by
    rw [← hp 5, Real.exp_le_exp]
    norm_num
    exact hl
  have hhigh : Real.exp (4*x - (K:ℝ)*Real.log 2) ≤ 1/r^4 := by
    rw [← hp 4, one_div, ← Real.exp_neg, Real.exp_le_exp]
    norm_num
    linarith only [hl, hbig, hlog, mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg K : (0:ℝ) ≤ _)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hlow (by positivity))
    (mul_le_mul_of_nonneg_left hhigh (by positivity))).trans_eq ?_
  rw [show r^9 = r^4 * r^5 by ring, ← div_div, div_mul_cancel₀ _ (pow_ne_zero 5 hr0.ne')]
  ring

theorem extended (D : Family α) (p r t : ℝ) (Y : Finset α → ℝ) (K : ℕ)
    (c : ℕ → ℝ) (M : ℝ) (hp : 0 < p) (hr : 2 ≤ r) (ht : 0 ≤ t)
    (hl : (Fintype.card α : ℝ) * Real.exp (-t) ≤ 5 * Real.log r)
    (hK : K < Fintype.card α) (hbig : 64 * Real.log r ≤ (K:ℝ))
    (hY : ∀ E, hit D E / p = (E.card : ℝ) - Y E / r)
    (hf : sliceExp Y (t/r) (K+1) ≤ 3) (hM : 0 ≤ M)
    (hc : ∀ h, h ≤ 90 → |c h| ≤ M)
    (hQ : ∀ k, k ≤ K → |sliceExp Y (t/r) k - binEval 90 c k| ≤ 1/r^9) :
    |comp D p t - ∑ h ∈ range (90+1), c h * (-1:ℝ)^h * kernel (Fintype.card α) h t| ≤
      (M+4)/r^4 := by
  have hr0 : 0 < r := by linarith only [hr]
  have hg := grouped D p r t Y K hp hr0 ht hK hY hf
  have hb := transfer_bound (Fintype.card α) K 90 c (sliceExp Y (t/r)) t
    (comp D p t) M (1/r^9) hK hM (by positivity) hc hQ hg
  rw [mul_assoc (4 : ℝ) (Fintype.card α : ℝ)] at hb
  exact hb.trans (transfer_error _ r M K hr hl hbig hM)

end SteinerTime

#print axioms SteinerTime.extended
