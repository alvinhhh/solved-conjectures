import YangBase
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Deriv

open Set
noncomputable section
namespace YangSharp

private theorem arsinh_chord {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    z * Real.arsinh 1 ≤ Real.arsinh z := by
  have hc : ConcaveOn ℝ (Ici (0 : ℝ)) Real.arsinh := by
    apply AntitoneOn.concaveOn_of_deriv (convex_Ici _)
      Real.continuous_arsinh.continuousOn Real.differentiable_arsinh.differentiableOn
    intro x hx y hy hxy
    have hcontactRatio : 0 ≤ x := interior_subset hx
    rw [(Real.hasDerivAt_arsinh y).deriv, (Real.hasDerivAt_arsinh x).deriv]
    simp only [← one_div]
    exact one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (by nlinarith))
  have h := hc.2 (show (1 : ℝ) ∈ Ici (0 : ℝ) from mem_Ici.mpr zero_le_one)
    (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) hz (sub_nonneg.mpr hz') (by linarith)
  simpa [smul_eq_mul, Real.arsinh_zero] using h

private theorem arithmetic_le_power {p x : ℝ} (hp : 1 ≤ p) (hx : 0 < x) :
    (1 + x) / 2 ≤ power p x := by
  have hp₀ : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have h := (convexOn_rpow hp).2 (show (1 : ℝ) ∈ Ici (0 : ℝ) from mem_Ici.mpr zero_le_one)
    (show x ∈ Ici 0 from mem_Ici.mpr hx.le) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, Real.one_rpow] at h
  have h' : ((1 + x) / 2) ^ p ≤ (1 + x ^ p) / 2 := by
    convert h using 1
    · congr 1
      ring
    · ring
  unfold power
  rw [one_div, ← Real.rpow_rpow_inv (show 0 ≤ (1 + x) / 2 by positivity) hp₀.ne']
  exact Real.rpow_le_rpow (by positivity) h' (by positivity)

private theorem power_positive {p x : ℝ} (hx : 0 < x) : 0 < power p x := by
  unfold power
  positivity

theorem ratio_le {p x : ℝ} (hp : 1 ≤ p) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ns x / power p x ≤ 1 / Real.arsinh 1 := by
  have hcontactRatio := hx.1
  have hd : 0 < 1 + x := by positivity
  have hz : 0 < (1 - x) / (1 + x) := div_pos (sub_pos.mpr hx.2) hd
  have hz' : (1 - x) / (1 + x) ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have ha : 0 < Real.arsinh 1 := Real.arsinh_pos_iff.mpr zero_lt_one
  have hb := Real.arsinh_pos_iff.mpr hz
  have hc := arsinh_chord hz.le hz'
  rw [div_mul_eq_mul_div, div_le_iff₀ hd] at hc
  rw [div_le_div_iff₀ (power_positive hcontactRatio) ha, one_mul, ns,
    div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (arithmetic_le_power hp hcontactRatio) hb.le]

theorem beta_le {p : ℝ} (hp : 1 ≤ p) : beta p ≤ 1 / Real.arsinh 1 := by
  unfold beta
  apply csSup_le
  · exact ⟨_, (1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ratio_le hp hx

theorem ns_le_upper {p x : ℝ} (hp : 1 ≤ p) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ns x ≤ upper p x := by
  unfold upper beta
  apply (div_le_iff₀ (power_positive hx.1)).mp
  apply le_csSup _ (mem_image_of_mem _ hx)
  use 1 / Real.arsinh 1
  rintro _ ⟨y, hy, rfl⟩
  exact ratio_le hp hy

end YangSharp
