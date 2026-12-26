import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The shifted exchange inequality for a three-weight population. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section
namespace HookShift

/-- At shift j the available plus count is m+s+t-j. -/
def rate (m s t z j : ℝ) : ℝ :=
  (m+s+t-j)*(z-2*j)+(m+j)*(s+2*j)

/-- A two-sided bound on the smaller of the ambient and sample sizes. -/
theorem min_factor {s t z k : ℝ} (hs : 1 ≤ s) (ht : 0 ≤ t)
    (hz : 0 ≤ z) (hk : k ≤ z+s) (hn : k ≤ 2*z-t) :
    k*(z+s+2*t) ≤ 2*(z+1)*(z+s+t-1) := by
  have h₁ := mul_le_mul_of_nonneg_right hk ht
  have h₂ := mul_le_mul_of_nonneg_right hn (show 0 ≤ z+s+t by linarith only [hs,hz,ht])
  linarith only [h₁,h₂,sq_nonneg t,hs,ht]

/-- The only integrality needed here is that no shift lies between u and m.
In the application u is m or m-1. Negative j are included. -/
theorem rate_factor {m s t z u j : ℝ}
    (hm : 0 ≤ m) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (hum : u ≤ m) (hz : m+u ≤ z)
    (hcut : j ≤ u ∨ m ≤ j) (hj : 2*j ≤ z) (hj' : j ≤ m+s+t) :
    2*m*s*(z+s) ≤ rate m s t z j * (z+s-u) := by
  have hden : 0 ≤ z+s-u := by linarith only [hm,hs,hz]
  have easy (h : 2*m*s+2*m*u ≤ rate m s t z j) :
      2*m*s*(z+s) ≤ rate m s t z j * (z+s-u) := by
    have hs' : 0 ≤ z-u := by linarith only [hm,hz]
    linarith only [mul_le_mul_of_nonneg_right h hden, mul_nonneg (mul_nonneg hm hu) hs']
  rcases hcut with hju|hmj
  · have hjm := hju.trans hum
    have lower :
        2*m*s+s*(u-j)+2*m*u-2*u*j+4*j^2 ≤ rate m s t z j := by
      unfold rate
      have h₁ := mul_nonneg (show 0 ≤ m+s-j by linarith only [hs,hjm]) (sub_nonneg.mpr hz)
      have h₂ := mul_nonneg ht (sub_nonneg.mpr hj)
      have h₃ := mul_nonneg (sub_nonneg.mpr hum) (sub_nonneg.mpr hjm)
      linarith only [h₁,h₂,h₃]
    rcases le_total m s with h|h
    · apply easy
      have h₁ := mul_nonneg (sub_nonneg.mpr (hum.trans h)) (sub_nonneg.mpr hju)
      linarith only [lower,h₁,sq_nonneg (2*u-3*j),sq_nonneg j]
    · have low : 2*m*s + m*u ≤ rate m s t z j := by
        linarith only [lower,mul_nonneg hs (sub_nonneg.mpr hju),
          mul_nonneg hu (sub_nonneg.mpr hum),sq_nonneg (u-j),sq_nonneg j]
      have hz' : 0 ≤ z-s-u := by linarith only [hz,h]
      linarith only [mul_le_mul_of_nonneg_right low hden, mul_nonneg (mul_nonneg hm hu) hz']
  · apply easy
    unfold rate
    have h₁ := mul_nonneg (sub_nonneg.mpr hj') (sub_nonneg.mpr hj)
    have h₂ := mul_le_mul (show 2*m ≤ m+j by linarith only [hmj])
      (show s+u ≤ s+2*j by linarith only [hum,hmj,hm]) (add_nonneg hs hu)
      (show 0 ≤ m+j by linarith only [hm,hmj])
    linarith only [h₁,h₂]

theorem quintic {m s t z u j k : ℝ}
    (hm : 0 ≤ m) (hs : 1 ≤ s) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (hum : u ≤ m) (hz : m+u ≤ z)
    (hcut : j ≤ u ∨ m ≤ j) (hj : 2*j ≤ z) (hj' : j ≤ m+s+t)
    (hk : k ≤ z+s) (hn : k ≤ 2*z-t) :
    (z+s)*k*m*s*(z+s+2*t) ≤ rate m s t z j * (z+s-u)*(z+1)*(z+s+t-1) := by
  have hz' := (add_nonneg hm hu).trans hz
  have hs' : 0 ≤ s := by linarith only [hs]
  have h₁ := mul_le_mul_of_nonneg_right
    (rate_factor hm hs' ht hu hum hz hcut hj hj')
    (mul_nonneg (show 0 ≤ z+1 by positivity) (show 0 ≤ z+s+t-1 by linarith only [hz',hs,ht]))
  have h₂ := mul_le_mul_of_nonneg_right (min_factor hs ht hz' hk hn)
    (show 0 ≤ (z+s)*m*s by positivity)
  linarith only [h₁,h₂]

/-- Inequality (3), with integer subset coordinates m,j and real populations.
The equations identify s=c-z, t=a-c+z-p-m and u=m-1+(c-b). -/
theorem exchange_bound {a b c n p z s t : ℝ} {m j : ℤ}
    (hm : 1 ≤ m) (hs : 1 ≤ s) (ht : 0 ≤ t)
    (hc : c = z+s) (hn : n = z+p+m) (ha : a ≤ c)
    (hb : c-1 ≤ b) (hb' : b ≤ c) (ht' : t = a-c+z-p-m)
    (hd : c-b-1 ≤ p-m) (hj : 2*(j:ℝ) ≤ z) (hj' : p+j ≤ a) :
    c * min c n * m * s * (c+2*t) ≤
    ((a-p-j)*(z-2*j)+(m+j:ℝ)*(s+2*j))*(b-m+1)*(z+1)*(c+t-1) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  let u : ℝ := m-1+(c-b)
  have hu : 0 ≤ u := by unfold u; linarith only [hm',hb']
  have hum : u ≤ m := by unfold u; linarith only [hb]
  have hz : (m:ℝ)+u ≤ z := by unfold u; linarith only [ha,ht',ht,hd]
  have hcut : (j:ℝ) ≤ u ∨ (m:ℝ) ≤ j := by
    rcases lt_or_ge j m with h|h
    · left
      have h' : (j:ℝ)+1 ≤ m := by exact_mod_cast Int.add_one_le_of_lt h
      unfold u
      linarith only [h',hb']
    · right; exact_mod_cast h
  have he : (m:ℝ)+s+t = a-p := by linarith only [ht',hc]
  have hden : z+s-u = b-m+1 := by unfold u; linarith only [hc]
  have r := quintic (m := (m:ℝ)) (j := (j:ℝ)) (k := min c n)
    (by linarith only [hm']) hs ht hu hum hz hcut hj (by linarith only [he,hj'])
    (by rw [← hc]; exact min_le_left _ _)
    (by linarith only [min_le_right c n,hn,ht',ha])
  unfold rate at r
  rw [he, hden, ← hc] at r
  exact r

#print axioms min_factor
#print axioms rate_factor
#print axioms quintic
#print axioms exchange_bound
end HookShift
#print axioms HookShift.rate
