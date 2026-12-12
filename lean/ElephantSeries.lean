import ElephantWeighted

open MeasureTheory Real Set Filter
open scoped ENNReal
noncomputable section
namespace Elephant.Inversion

variable {b s : ℝ} {f g : ℝ → ℝ}

theorem conv_meas (hf : Measurable f) (hg : Measurable g) :
    Measurable (conv f g) := by
  have hm : Measurable (fun p : ℝ × ℝ => f p.2 * g (p.1-p.2)) := by fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem conv_int (hf : Integrable f) (hg : Integrable g) : Integrable (conv f g) :=
  hf.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hg

theorem conv_integral (hf : Integrable f) (hg : Integrable g) :
    (∫ t, conv f g t) = (∫ t, f t) * ∫ t, g t :=
  integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf hg

theorem tilt_conv (b : ℝ) (f g : ℝ → ℝ) :
    tilt b (conv f g) = conv (tilt b f) (tilt b g) := by
  ext t
  unfold tilt conv
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [mul_mul_mul_comm (exp (b*u)) (f u), ← exp_add, show b*u+b*(t-u) = b*t by ring]

theorem Weighted.conv (hf : Weighted b f) (hg : Weighted b g) :
    Weighted b (Elephant.Inversion.conv f g) := by
  refine ⟨conv_meas hf.meas hg.meas, ?_, ?_⟩
  · intro t ht
    unfold Elephant.Inversion.conv
    have hz (u : ℝ) : f u * g (t-u) = 0 := by
      by_cases hu : u < 0
      · rw [hf.neg u hu, zero_mul]
      rw [hg.neg _ (by linarith), mul_zero]
    simp_rw [hz, integral_zero]
  · rw [tilt_conv]
    exact conv_int hf.int hg.int

theorem Weighted.lap_conv (hf : Weighted b f) (hg : Weighted b g) (hs : -s ≤ b) :
    lap (Elephant.Inversion.conv f g) s = lap f s * lap g s := by
  rw [lap, tilt_conv]
  exact conv_integral (hf.lower hs).int (hg.lower hs).int

theorem Weighted.norm_conv (hf : Weighted b f) (hg : Weighted b g) :
    wnorm b (Elephant.Inversion.conv f g) ≤ wnorm b f * wnorm b g := by
  unfold wnorm
  rw [← conv_integral hf.int.abs hg.int.abs]
  refine integral_mono (hf.conv hg).int.abs (conv_int hf.int.abs hg.int.abs) ?_
  intro t
  rw [tilt_conv]
  simpa only [Elephant.Inversion.conv, abs_mul] using
    (abs_integral_le_integral_abs (μ := volume) (f := fun u => tilt b f u * tilt b g (t-u)))

variable {F : ℕ → ℝ → ℝ}

theorem tilt_tsum (b : ℝ) (F : ℕ → ℝ → ℝ) :
    tilt b (fun t => ∑' n, F n t) = fun t => ∑' n, tilt b (F n) t := by
  ext t
  exact tsum_mul_left.symm

theorem Weighted.enorm_integral (hf : Weighted b f) :
    ∫⁻ t, ‖tilt b f t‖ₑ = ENNReal.ofReal (wnorm b f) := by
  rw [wnorm, ofReal_integral_eq_lintegral_ofReal hf.int.abs (ae_of_all _ fun _ => abs_nonneg _)]
  simp only [Real.enorm_eq_ofReal_abs]

theorem weighted_tsum (hF : ∀ n, Weighted b (F n))
    (hS : Summable fun n => wnorm b (F n)) :
    Weighted b (fun t => ∑' n, F n t) ∧
    wnorm b (fun t => ∑' n, F n t) ≤ ∑' n, wnorm b (F n) := by
  have hbound : (∫⁻ t, ‖tilt b (fun x => ∑' n, F n x) t‖ₑ) ≤
      ENNReal.ofReal (∑' n, wnorm b (F n)) := by
    rw [tilt_tsum, ENNReal.ofReal_tsum_of_nonneg (fun n => wnorm_nonneg b (F n)) hS]
    refine (lintegral_mono (fun t => enorm_tsum_le_tsum_enorm
      (f := fun n => tilt b (F n) t))).trans ?_
    rw [lintegral_tsum (fun n => (hF n).int.aestronglyMeasurable.enorm)]
    exact le_of_eq (tsum_congr fun n => (hF n).enorm_integral)
  have hm : Measurable (fun t => ∑' n, F n t) := Measurable.tsum (fun n => (hF n).meas)
  have hw : Weighted b (fun t => ∑' n, F n t) := by
    refine ⟨hm, ?_, (tilt_meas b hm).aestronglyMeasurable,
      hbound.trans_lt ENNReal.ofReal_lt_top⟩
    intro t ht
    simp [fun n => (hF n).neg t ht]
  rw [hw.enorm_integral] at hbound
  exact ⟨hw, (ENNReal.ofReal_le_ofReal_iff
    (tsum_nonneg fun n => wnorm_nonneg b (F n))).mp hbound⟩

theorem lap_tsum (hF : ∀ n, Weighted b (F n))
    (hS : Summable fun n => wnorm b (F n)) (hs : -s ≤ b) :
    lap (fun t => ∑' n, F n t) s = ∑' n, lap (F n) s := by
  rw [lap, tilt_tsum]
  apply (integral_tsum_of_summable_integral_norm
    (F := fun n => tilt (-s) (F n)) (fun n => ((hF n).lower hs).int) ?_).symm
  exact Summable.of_nonneg_of_le (fun n => wnorm_nonneg _ _)
    (fun n => (hF n).norm_mono hs) hS

/-- Index zero is the first convolution power, leaving out the unit mass. -/
def power (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | n+1 => conv (power f n) f

def series (f : ℝ → ℝ) (t : ℝ) := ∑' n, power f n t

theorem Weighted.power_weighted (hf : Weighted b f) (n : ℕ) :
    Weighted b (power f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact ih.conv hf

theorem Weighted.norm_power (hf : Weighted b f) (n : ℕ) :
    wnorm b (power f n) ≤ (wnorm b f)^n * wnorm b f := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    rw [pow_succ]
    exact ((hf.power_weighted n).norm_conv hf).trans
      (mul_le_mul_of_nonneg_right ih (wnorm_nonneg _ _))

theorem Weighted.lap_power (hf : Weighted b f) (hs : -s ≤ b) (n : ℕ) :
    lap (power f n) s = (lap f s)^n * lap f s := by
  induction n with
  | zero => simp [power]
  | succ n ih => rw [power, (hf.power_weighted n).lap_conv hf hs, ih, pow_succ]

theorem Weighted.geometric (hf : Weighted b f) (hq : wnorm b f < 1) :
    Weighted b (series f) ∧ wnorm b (series f) ≤ wnorm b f / (1-wnorm b f) ∧
    ∀ s, -s ≤ b → lap (series f) s = lap f s / (1-lap f s) := by
  have hp := wnorm_nonneg b f
  have hgeo := (hasSum_geometric_of_abs_lt_one
    ((abs_of_nonneg hp).trans_lt hq)).mul_right (wnorm b f)
  have hS := Summable.of_nonneg_of_le (fun n => wnorm_nonneg b (power f n))
    hf.norm_power hgeo.summable
  obtain ⟨hw, hb⟩ := weighted_tsum hf.power_weighted hS
  refine ⟨hw, hb.trans ?_, ?_⟩
  · rw [div_eq_inv_mul, ← hgeo.tsum_eq]
    exact hS.tsum_le_tsum hf.norm_power hgeo.summable
  intro s hs
  unfold series
  rw [lap_tsum hf.power_weighted hS hs, div_eq_inv_mul]
  simp_rw [hf.lap_power hs]
  exact ((hasSum_geometric_of_abs_lt_one ((hf.lap_bound hs).trans_lt hq)).mul_right _).tsum_eq

end Elephant.Inversion
