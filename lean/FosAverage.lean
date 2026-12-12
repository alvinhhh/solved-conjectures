import FosDet
import FosRand
import FosSample
import FosFubini

/-! Transfer the uniform quota estimate to the mean of the lower median. -/

namespace Fos
open MeasureTheory Filter
noncomputable section

private theorem sample_upper (n k : ℕ) (hn : 0 < n) (hk : 2*k = n)
    (h d e : ℝ → ℝ) (C : ℝ) (hh : QuotaTest h d e C) :
    ∀ᵐ y ∂cube n, (n:ℝ)^2 * ((∫ q in (0:ℝ)..1, h q * pivot k y q) -
        raw (rankValue y k) / ((n:ℝ) * mix (rankValue y k))) ≤
      approxBias k y + 400*C / Real.sqrt n := by
  filter_upwards [cube_bounds n, cube_injective n] with y hy hi
  obtain ⟨hw,hw1,hcap,hQ⟩ := sample_weights hn y hy
  obtain ⟨i,_,he,hp⟩ := sample_rank hn y hy hi k (by omega) (by omega)
  have hbs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have hb : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have H := deterministic (weights y) i n (Real.sqrt n) hb hbs hw hw1 hcap hQ h d e C hh
  simp_rw [hp]
  rw [he] at H
  unfold approxBias
  dsimp only
  linarith only [H]

private theorem power_bound (n k : ℕ) (hn : 0 < n) (hk : 2*k = n)
    (h d e : ℝ → ℝ) (C : ℝ) (hh : QuotaTest h d e C) :
    (n:ℝ)^2 * ((∫ q in (0:ℝ)..1, h q * power n k q) - prediction n k) ≤
      -(eps / 32) + 400*C / Real.sqrt n := by
  obtain ⟨_, hi, he⟩ := power_fubini n k h hh.continuous
  obtain ⟨hb, hv, hmean⟩ := sample_bias n k hn hk
  have hc : Integrable (fun _ : Fin n → ℝ => 400*C / Real.sqrt n) (cube n) := integrable_const _
  have H := integral_mono_ae ((hi.sub' hv).const_mul ((n:ℝ)^2)) (hb.add hc)
    (sample_upper n k hn hk h d e C hh)
  simp only [Pi.add_apply] at H
  rw [integral_const_mul, integral_sub hi hv, integral_add hb hc, integral_const,
    probReal_univ, one_smul] at H
  rw [he, prediction]
  exact H.trans (by linarith only [hmean])

private theorem scaled_identity (k : ℕ) (h d e : ℝ → ℝ) (C : ℝ)
    (hh : QuotaTest h d e C) :
    (∫ q in (0:ℝ)..1, h q * discrepancy k q) =
    ((2*k:ℕ):ℝ)^2 * ((∫ q in (0:ℝ)..1, h q * power (2*k) k q) - prediction (2*k) k) := by
  have hi := (power_fubini (2*k) k h hh.continuous).1
  have hj := (hh.continuous.intervalIntegrable 0 1 (μ := volume)).mul_const (prediction (2*k) k)
  have H (q : ℝ) : h q * discrepancy k q =
      ((2*k:ℕ):ℝ)^2 * (h q * power (2*k) k q - h q * prediction (2*k) k) := by
    unfold discrepancy
    ring
  simp_rw [H]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi hj,
    intervalIntegral.integral_mul_const, hh.norm, one_mul]

/-- A fixed negative bias for every localized quota test, once k is large enough. -/
theorem negative_average (h d e : ℝ → ℝ) (C : ℝ) (hh : QuotaTest h d e C) :
    ∀ᶠ k : ℕ in atTop, (∫ q in (0:ℝ)..1, h q * discrepancy k q) ≤ -(eps/64) := by
  have hC := hh.pos
  have he : 0 < eps / 64 := by unfold eps; norm_num
  obtain ⟨N, hN⟩ := exists_nat_gt ((400*C/(eps/64))^2)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with k hk h1
  have hn : 0 < 2*k := by omega
  have hr : 0 < ((2*k:ℕ):ℝ) := by exact_mod_cast hn
  have hNk : (N:ℝ) ≤ ((2*k:ℕ):ℝ) := by exact_mod_cast (show N ≤ 2*k by omega)
  have hu : 400*C / Real.sqrt ((2*k:ℕ):ℝ) ≤ eps/64 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hr), mul_comm (eps/64), ← div_le_iff₀ he]
    exact (Real.le_sqrt (div_nonneg (by positivity) he.le) hr.le).mpr (hN.le.trans hNk)
  rw [scaled_identity k h d e C hh]
  exact (power_bound (2*k) k hn rfl h d e C hh).trans (by linarith only [hu])

end
end Fos

#print axioms Fos.negative_average
