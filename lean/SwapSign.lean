import Mathlib

/-!
# The sign of a resolvent difference for two qutrits

The two real matrices below have diagonal entries s + j/6 for j = 1, 2, 3
and common off-diagonal entry ±1/144.
-/

namespace SwapSign

noncomputable def k : ℝ := 1 / 144

noncomputable def d : ℝ := 1 / 24

noncomputable def shifted (s a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![s + 1/6, a, a; a, s + 2/6, a; a, a, s + 3/6]

theorem det_shifted (s a : ℝ) :
    (shifted s a).det = (s + 1/6) * (s + 2/6) * (s + 3/6)
      - a^2 * ((s + 1/6) + (s + 2/6) + (s + 3/6)) + 2 * a^3 := by
  simp [shifted, Matrix.det_fin_three]
  ring

theorem det_neg_pos {s : ℝ} (hs : 0 ≤ s) : 0 < (shifted s (-k)).det := by
  rw [det_shifted]
  unfold k
  have h₂ : 0 ≤ s^2 := sq_nonneg s
  have h₃ : 0 ≤ s^3 := pow_nonneg hs _
  linarith

theorem det_gap (s : ℝ) :
    (shifted s k).det - (shifted s (-k)).det = 4 * k^3 := by
  rw [det_shifted, det_shifted]
  ring

theorem det_pos {s : ℝ} (hs : 0 ≤ s) : 0 < (shifted s k).det := by
  have hk : 0 < 4 * k^3 := by norm_num [k]
  linarith [det_gap s, det_neg_pos hs]

theorem cofactor_diff (s a : ℝ) :
    (shifted s a).adjugate 1 1 - (shifted s a).adjugate 0 0 =
      -(2/6 - 1/6) * (s + 3/6) := by
  simp [shifted, Matrix.adjugate_fin_three]
  ring

/-- The difference of the two diagonal entries paired with the nonzero
diagonal entries of the perturbation. -/
noncomputable def pairing (s a : ℝ) : ℝ :=
  d * ((shifted s a)⁻¹ 1 1 - (shifted s a)⁻¹ 0 0)

theorem pairing_eq (s a : ℝ) :
    pairing s a = -d * (2/6 - 1/6) * (s + 3/6) / (shifted s a).det := by
  unfold pairing
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
    ← mul_sub, cofactor_diff]
  ring

noncomputable def kernel (s : ℝ) : ℝ :=
  (s + 3/6) / ((shifted s k).det * (shifted s (-k)).det)

theorem kernel_pos {s : ℝ} (hs : 0 ≤ s) : 0 < kernel s := by
  exact div_pos (by linarith) (mul_pos (det_pos hs) (det_neg_pos hs))

theorem pairing_gap {s : ℝ} (hs : 0 ≤ s) :
    pairing s k - pairing s (-k) = 4 * d * k^3 * (2/6 - 1/6) * kernel s := by
  rw [pairing_eq, pairing_eq, kernel]
  have hp := (det_pos hs).ne'
  have hm := (det_neg_pos hs).ne'
  have aux (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
      -d * (2/6 - 1/6) * (s + 3/6) / x - -d * (2/6 - 1/6) * (s + 3/6) / y =
        (x - y) * d * (2/6 - 1/6) * ((s + 3/6) / (x * y)) := by
    field_simp
    ring
  rw [aux _ _ hp hm, det_gap]
  ring

theorem pairing_gap_pos {s : ℝ} (hs : 0 ≤ s) :
    0 < pairing s k - pairing s (-k) := by
  rw [pairing_gap hs]
  exact mul_pos (by norm_num [k, d]) (kernel_pos hs)

open MeasureTheory Set

theorem integral_pos (hint : IntegrableOn kernel (Ici 0)) :
    0 < ∫ s in Ici (0 : ℝ), kernel s := by
  have h : 0 ≤ᵐ[volume.restrict (Ici (0 : ℝ))] kernel := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    exact (kernel_pos hs).le
  rw [integral_pos_iff_support_of_nonneg_ae h hint]
  have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support kernel ∩ Ici 0 := by
    intro s hs
    exact ⟨(kernel_pos hs.1.le).ne', hs.1.le⟩
  rw [Measure.restrict_apply' measurableSet_Ici]
  exact lt_of_lt_of_le (by simp [Real.volume_Ioo]) (measure_mono hsub)

theorem no_midpoint_max {F : ℝ → ℝ} (hint : IntegrableOn kernel (Ici 0))
    (hF : HasDerivAt F (4 * d * k^3 * (2/6 - 1/6) *
      ∫ s in Ici (0 : ℝ), kernel s) 0) : ¬ IsLocalMax F 0 := by
  intro h
  exact (mul_pos (show 0 < 4 * d * k^3 * (2/6 - 1/6) by norm_num [d, k])
    (integral_pos hint)).ne' (h.hasDerivAt_eq_zero hF)

#print axioms det_shifted
#print axioms det_neg_pos
#print axioms det_gap
#print axioms det_pos
#print axioms cofactor_diff
#print axioms pairing_eq
#print axioms kernel_pos
#print axioms pairing_gap
#print axioms pairing_gap_pos
#print axioms integral_pos
#print axioms no_midpoint_max

end SwapSign
