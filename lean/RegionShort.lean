import RegionDefs

open SketchLimit

namespace SketchRegion

-- Scaling by t keeps the induction valid at d = 0.
private theorem power_gap {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (d : ℕ) :
    (d : ℝ) * (1+t) * t^d * (1-t) ≤ t * (1 - (t^d)^2) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h (n : ℕ) : 0 ≤ 1 - t^n :=
      sub_nonneg.mpr (pow_le_one₀ ht.le ht1.le)
    have hstep := mul_nonneg (mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr ht1.le))
      (h d)) (h (d+1))
    rw [pow_succ] at hstep
    rw [Nat.cast_succ, pow_succ]
    linarith only [mul_le_mul_of_nonneg_left ih ht.le, hstep]

theorem short_bound {t : ℝ} {d : ℕ} (ht : 0 < t) (ht1 : t < 1) (hd : 0 < d)
    (hroot : 1 ≤ t^(2*d)*(1+((2*d:ℕ):ℝ)*(1+t))) :
    (1-t+2*t^(2*d+1))/(1+t) ≤ t^d := by
  have hpow : t^(2*d) = (t^d)^2 := by rw [Nat.mul_comm, pow_mul]
  rw [hpow, Nat.cast_mul, Nat.cast_ofNat] at hroot
  have hsmall : 1-t ≤ 2*t^(d+1) := by
    apply le_of_mul_le_mul_left _ (show 0 < (d : ℝ) * (1+t) * t^d by positivity)
    rw [pow_succ]
    linarith only [power_gap ht ht1 d, mul_le_mul_of_nonneg_left hroot ht.le]
  have hgap := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ ht.le ht1.le (n := d)))
    (sub_nonneg.mpr hsmall)
  apply (div_le_iff₀ (by positivity : 0 < 1+t)).mpr
  rw [pow_succ, hpow]
  rw [pow_succ] at hgap
  linarith only [hgap]

end SketchRegion
