import AllocMaximum

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SeriesAllocation
open Set Filter Topology CriticalDirection

def Cap (a b c : ℝ) : Prop := ∀ t : ℝ, 0 < t → phi (a*t) (b*t) ≤ c*t

theorem cap_large {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    Cap a b c := by
  intro t ht
  have xa := F_pos (mul_pos ha ht)
  have xb := F_pos (mul_pos (ha.trans_le hab) ht)
  rw [phi, div_le_iff₀ (add_pos xa xb)]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbc ht.le) xa.le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hab.trans hbc) ht.le) xb.le]

theorem cap_peak {a b c : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b) :
    Cap a b c ↔ (b-a)*(b-c)*Real.exp (a * peak a b (c-a) (b-c)) ≤ (a+b)*(a+b-c) := by
  have hab := hac.trans hcb
  have hb := ha.trans hab
  have hj := sub_pos.mpr hac
  have hk := sub_pos.mpr hcb
  let p := peak a b (c-a) (b-c)
  constructor
  · intro h
    rcases lt_or_ge 0 p with hp | hp
    · have hh := (score_cap (c := c) ha hb hp).mp (h p hp)
      have he : (c-a)*Real.exp (b*p) = (b-c)*Real.exp (a*p) := peak_eq hab hj hk
      change (b-a)*(b-c)*Real.exp (a*p) ≤ _
      linarith only [hh, congrArg (fun w => a*w) he]
    · have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha.le hp)
      have hl := mul_le_mul_of_nonneg_left he (mul_pos (sub_pos.mpr hab) hk).le
      change (b-a)*(b-c)*Real.exp (a*p) ≤ _
      linarith only [hl, mul_pos ha hk, mul_pos ha hb, sq_nonneg a]
  · intro h t ht
    apply (score_cap ha hb ht).mpr
    exact (maximum ha hab hj hk t).trans h

#print axioms Cap
#print axioms cap_large
#print axioms cap_peak
end SeriesAllocation
