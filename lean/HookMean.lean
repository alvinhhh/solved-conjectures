import HookShift
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! From pointwise exchange bounds to a comparison of adjacent means. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section
namespace HookShift
open Finset

def rise (a c p m z : ℝ) : ℝ := (a-p)*z+m*(c-z)

/-- Both possible increments of the exchange statistic, weighted by the
conditional probability q of decreasing the minus count. -/
theorem move_identity {a c p m z t : ℝ} (h : t = a-c+z-p-m) (q : ℝ) :
    rise a c p m z -
      ((1-q)*rise a c (p+1) m (z-1) + q*rise a c p (m-1) (z+1)) =
      c+t-1-(c+2*t)*q := by
  rw [h]
  unfold rise
  ring

/-- The complement with signs exchanged preserves the statistic. -/
theorem complement (a b c p m z : ℝ) :
    rise b c (b-m) (a-p) (c-z) = rise a c p m z ∧
    b-c+(c-z)-(b-m)-(a-p) = -c-(a-c+z-p-m) := by
  unfold rise
  constructor <;> ring

theorem middle {c t q : ℝ} (h₁ : 1-c ≤ t) (h₂ : t ≤ -1)
    (h₃ : 0 ≤ q) (h₄ : q ≤ 1) :
    0 ≤ c+t-1-(c+2*t)*q := by
  linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₄),
    mul_nonneg (sub_nonneg.mpr h₂) h₃]

/-- The increasing edge case, with x,y denoting the two row sizes. -/
theorem increasing {m s z c t b q x y : ℝ}
    (hs : 1 ≤ s) (hz : 0 ≤ z) (hm : 0 ≤ m) (ht : 0 ≤ t)
    (hc : c = z+s) (hmt : m+t ≤ z) (hb : s ≤ b-m+1)
    (hy : 0 < y) (hxy : x ≤ y) (hq : 0 ≤ q)
    (hcap : q*y*(b-m+1)*(z+1) ≤ x*m*s) :
    0 ≤ c+t-1-(c+2*t)*q := by
  have hs' : 0 < s := by linarith only [hs]
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
    (mul_nonneg hq hy.le)) (show 0 ≤ z+1 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hxy (mul_nonneg hm hs'.le)
  have h₃ : q*(z+1) ≤ m := by
    apply le_of_mul_le_mul_left _ (mul_pos hy hs')
    linarith only [h₁,h₂,hcap]
  have h₄ : 0 ≤ 1-q := by
    apply nonneg_of_mul_nonneg_left _ (show 0 < z+1 by positivity)
    linarith only [h₃,hmt,ht]
  linarith only [h₃,hmt,mul_nonneg h₄
    (show 0 ≤ c+2*t-(z+1) by linarith only [hc,hs,ht])]

/-- Averaging (3) over any finite law of feasible integer shifts. x and y
are the two population counts, back is the mean reverse rate on the right.
The mass constraint is the target-marginal bound on the second move. -/
theorem decreasing {ι : Type*} (I : Finset ι) (w : ι → ℝ) (j : ι → ℤ)
    {a b c n p z s t x y q back : ℝ} {m : ℤ}
    (hm : 1 ≤ m) (hs : 1 ≤ s) (ht : 0 ≤ t) (hz : 0 ≤ z)
    (hc : c = z+s) (hn : n = z+p+m) (ha : a ≤ c)
    (hb : c-1 ≤ b) (hb' : b ≤ c) (ht' : t = a-c+z-p-m)
    (hd : c-b-1 ≤ p-m) (hbm : (m:ℝ) ≤ b)
    (hj : ∀ i ∈ I, 2*(j i:ℝ) ≤ z) (hj' : ∀ i ∈ I, p+j i ≤ a)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hone : ∑ i ∈ I, w i = 1)
    (hx : 0 ≤ x) (hy : 0 < y) (hback : 0 < back) (hub : back ≤ c*min c n)
    (hbalance : x * (∑ i ∈ I, w i * rise a c (p+j i) (m+j i) (z-2*j i)) = y*back)
    (hcap : q*y*(b-m+1)*(z+1) ≤ x*m*s) :
    0 ≤ c+t-1-(c+2*t)*q := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmf : (0:ℝ) ≤ m := by linarith only [hm']
  have hsf : 0 ≤ s := by linarith only [hs]
  have hcf : 0 ≤ c+2*t := by linarith only [hc,hz,hs,ht]
  let K := (b-m+1)*(z+1)*(c+t-1)
  have h₁ :
      (∑ i ∈ I, w i)*(back*(m:ℝ)*s*(c+2*t)) ≤
      (∑ i ∈ I, w i * rise a c (p+j i) (m+j i) (z-2*j i))*K := by
    rw [sum_mul, sum_mul]
    apply sum_le_sum
    intro i hi
    have bound := exchange_bound hm hs ht hc hn ha hb hb' ht' hd (hj i hi) (hj' i hi)
    have step : back*(m:ℝ)*s*(c+2*t) ≤ rise a c (p+j i) (m+j i) (z-2*j i)*K := by
      have h₂ := mul_le_mul_of_nonneg_right hub (mul_nonneg (mul_nonneg hmf hsf) hcf)
      unfold rise K
      rw [hc] at bound ⊢
      rw [hc] at h₂
      linarith only [bound,h₂]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left step (hw i hi)
  rw [hone,one_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ hx
  rw [← mul_assoc x _ K, hbalance] at h₂
  have h₃ := mul_le_mul_of_nonneg_right hcap (mul_nonneg hback.le hcf)
  have h₄ : 0 < b-m+1 := by linarith only [hbm]
  apply nonneg_of_mul_nonneg_left _ (show 0 < y*back*(b-m+1)*(z+1) by positivity)
  unfold K at h₂
  linarith only [h₂,h₃]

/-- Adjacent mean comparisons imply log-concavity by double counting. -/
theorem minor {x y z r r' s s' : ℝ}
    (hy : 0 ≤ y) (hr : 0 < r) (hs : 0 < s') (hs₀ : 0 ≤ s)
    (hr' : r' ≤ r) (hs' : s ≤ s')
    (he : x*r=y*s) (he' : y*r'=z*s') : x*z ≤ y*y := by
  have h := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hr' hs₀).trans (mul_le_mul_of_nonneg_left hs' hr.le))
    (mul_nonneg hy hy)
  apply le_of_mul_le_mul_left _ (mul_pos hr hs)
  calc
    r*s'*(x*z) = x*r*(z*s') := by ring
    _ = y*s*(y*r') := by rw [he, ← he']
    _ ≤ r*s'*(y*y) := by linarith only [h]

#print axioms move_identity
#print axioms complement
#print axioms middle
#print axioms increasing
#print axioms decreasing
#print axioms minor
end HookShift
#print axioms HookShift.rise
