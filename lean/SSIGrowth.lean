import SSIRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace SSI

/-- Multiplying by the smaller quota side avoids a case split at the cutoff. -/
private theorem rate_sq {q δ : ℝ} (hδ : 0 < δ) (hμ : 0 < min q (1-q)) :
    rate q δ ^ 2 * min q (1-q) ≤ min δ (min q (1-q)) := by
  have hr : 0 ≤ rate q δ := le_min zero_le_one (Real.sqrt_nonneg _)
  apply le_min
  · apply (le_div_iff₀ hμ).mp
    have h := (sq_le_sq₀ hr (Real.sqrt_nonneg (δ / min q (1-q)))).mpr (min_le_right _ _)
    rwa [Real.sq_sqrt (div_nonneg hδ.le hμ.le)] at h
  · have h := (sq_le_sq₀ hr zero_le_one).mpr (min_le_left _ _)
    rw [one_pow] at h
    exact mul_le_of_le_one_left hμ.le h

private theorem prob_linear {k p : ℝ} (hk : 1 ≤ k) (hp : 0 < p)
    (hp2 : 1 ≤ 4*k*p^2) : 1 ≤ 4*k*p := by
  rcases le_total p 1 with h | h
  · have hsq : p^2 ≤ p := by rw [sq]; exact mul_le_of_le_one_left hp.le h
    exact hp2.trans (mul_le_mul_of_nonneg_left hsq (by linarith only [hk]))
  · have hprod := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*k by linarith only [hk])
    linarith only [hprod, hk]

theorem growth (q δ p c d : ℝ) (k m : ℕ) (hq : 0 < q) (hq1 : q < 1) (hδ : 0 < δ)
    (hk : 4 ≤ k) (hm : 3*k ≤ 2*m)
    (hs : (k : ℝ) * min δ (min q (1-q)) ≤ 5*min q (1-q))
    (hc : 0 < c) (hcap : (2*(m:ℝ))*c ≤ 1) (hp : 0 < p) (hp2 : 1 ≤ 4*(k:ℝ)*p^2)
    (hd : (m:ℝ)*(p/(16*(2*(m:ℝ)+1)) - 2*c*(1/(1024*(k:ℝ)))) ≤ d) :
    rate q δ ≤ 512 * d := by
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hk0 : 0 < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk1
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hμ : 0 < min q (1-q) := lt_min hq (sub_pos.mpr hq1)
  have hsq : (k : ℝ) * rate q δ ^ 2 ≤ 5 := by
    apply (mul_le_mul_iff_left₀ hμ).mp
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (rate_sq hδ hμ) hk0.le).trans hs
  have hrate : rate q δ ≤ 5*p := by
    have hr : 0 ≤ rate q δ := le_min zero_le_one (Real.sqrt_nonneg _)
    apply (sq_le_sq₀ hr (by positivity : 0 ≤ 5*p)).mp
    apply (mul_le_mul_iff_right₀ hk0).mp
    linarith only [hsq, hp2]
  have hgain : p/64 ≤ (m : ℝ) * (p/(16*(2*(m : ℝ)+1))) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [hp, mul_le_mul_of_nonneg_right hm1 hp.le]
  have hcost : (m : ℝ) * (2*c*(1/(1024*(k : ℝ)))) ≤ p/256 := by
    have he : 1 / (1024 * (k : ℝ)) ≤ p / 256 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [prob_linear hk1 hp hp2]
    rw [← mul_assoc, ← mul_assoc, mul_comm (m : ℝ) 2]
    have hmc : 0 ≤ 2 * (m : ℝ) * c := mul_nonneg (by positivity) hc.le
    exact (mul_le_mul_of_nonneg_left he hmc).trans (mul_le_of_le_one_left (by positivity) hcap)
  rw [mul_sub] at hd
  linarith only [hrate, hgain, hcost, hd, hp]

end SSI

#print axioms SSI.growth
