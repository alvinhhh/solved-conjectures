import ElephantColumns

open MeasureTheory Real Set Elephant.Inversion Filter
noncomputable section
namespace Elephant.Interpolation.Lift

variable {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] {f g : ℝ → ℝ}
  {K L : ℝ} {F G : SeqR}

theorem pair_mix (B : Bounds) (hf : Input μ f K F) (hg : Input ν g L G)
    (hne : ∀ᵐ x ∂μ, ∀ᵐ z ∂ν, x ≠ z) :
    Small (8*K*L) (mix F G) ∧ Regular (8*K*L) (mix F G) := by
  let a := fun p : ℝ × ℝ => f p.1 * g p.2
  let H := fun p : ℝ × ℝ => 8 * (bill f p.1 * bill g p.2)
  let D := fun (p : ℝ × ℝ) y => a p * U p.1 p.2 y
  let R := fun (p : ℝ × ℝ) y => a p * UR p.1 p.2 y
  let C := fun p : ℝ × ℝ => a p * (2 * U p.1 p.2 0)
  have ma : Measurable a := (hf.meas.comp measurable_fst).mul (hg.meas.comp measurable_snd)
  have md : Measurable (Function.uncurry D) := (ma.comp measurable_fst).mul
    (measurable_U (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
      measurable_snd)
  have mr : Measurable (Function.uncurry R) := (ma.comp measurable_fst).mul
    (measurable_UR (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
      measurable_snd)
  have mc : Measurable C := ma.mul (measurable_const.mul
    (measurable_U measurable_fst measurable_snd measurable_const))
  have hi : Integrable H (μ.prod ν) := (hf.finite.mul_prod hg.finite).const_mul _
  have hn (p) : 0 ≤ H p := mul_nonneg (by norm_num) (mul_nonneg (bill_nn _ _) (bill_nn _ _))
  have hk : (∫ p, H p ∂μ.prod ν) ≤ 8*K*L := by
    unfold H
    rw [integral_const_mul, integral_prod_mul (bill f) (bill g), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hf.bound hg.bound (integral_nonneg (bill_nn _))
      ((integral_nonneg (bill_nn _)).trans hf.bound)) (by norm_num)
  have good := good_pairs hf hg hne
  constructor
  · have hd : ∀ᵐ p ∂μ.prod ν, Density (3/4) (D p) ∧ cost (3/4) (D p) ≤ H p := by
      filter_upwards [good] with p hp
      apply scaled (hn p)
      intro h
      obtain ⟨hx,hz,nx,nz,_⟩ := hp h
      exact ⟨B.den hx hz, estimate le_rfl (B.costU hx hz nx nz)⟩
    obtain ⟨w,hw,hc,he⟩ := collapse (by norm_num : (0:ℝ) ≤ 3/4) md hi hd
    refine ⟨w,hw,hc.trans hk,?_⟩
    funext n
    rw [he, ← (product_moment hf hg n).2]
    apply integral_congr_ae
    filter_upwards [good] with p hp
    change moment (fun y => a p * U p.1 p.2 y) n = a p * mix (atom p.1) (atom p.2) n
    rw [moment_smul]
    by_cases h : a p = 0
    · simp [h]
    rw [U_moment (hp h).2.2.2.2]
  · have hr : ∀ᵐ p ∂μ.prod ν, Density (3/2) (R p) ∧ cost (3/2) (R p) ≤ H p := by
      filter_upwards [good] with p hp
      apply scaled (hn p)
      intro h
      obtain ⟨hx,hz,nx,nz,_⟩ := hp h
      exact ⟨B.rem hx hz nx nz, estimate (by norm_num : (4:ℝ) ≤ 8) (B.costR hx hz nx nz)⟩
    have hc : ∀ᵐ p ∂μ.prod ν, |C p| ≤ H p := by
      filter_upwards [good] with p hp
      by_cases h : a p = 0
      · simpa only [C, h, zero_mul, abs_zero] using hn p
      obtain ⟨hx,hz,_⟩ := hp h
      rw [show C p = a p * (2 * U p.1 p.2 0) from rfl, abs_mul, abs_mul (2:ℝ), abs_of_pos
        (by norm_num : (0:ℝ) < 2)]
      apply estimate (x := p.1) (z := p.2) (by norm_num : (2:ℝ) ≤ 8)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (B.val hx hz) (by norm_num)
    have ic : Integrable C (μ.prod ν) := hi.mono' mc.aestronglyMeasurable hc
    obtain ⟨w,hw,hcost,he⟩ := collapse (by norm_num : (0:ℝ) ≤ 3/2) mr hi hr
    obtain ⟨hwf,hle⟩ := fold_weighted hw
    refine ⟨∫ p, C p ∂μ.prod ν, fold w, abs_integral_le_integral_abs.trans
      ((integral_mono_ae ic.abs hi hc).trans hk), hwf, hle.trans (hcost.trans hk), ?_⟩
    intro n
    rw [fold_lap hw, he, ← (product_moment hf hg (2*n)).2, ← integral_div]
    rw [add_comm, ← sub_eq_iff_eq_add]
    rw [← integral_sub (product_moment hf hg (2*n)).1 (ic.div_const _)]
    apply integral_congr_ae
    filter_upwards [good] with p hp
    change a p * mix (atom p.1) (atom p.2) (2*n) - a p * (2 * U p.1 p.2 0) / _ =
      moment (fun y => a p * UR p.1 p.2 y) (2*n)
    rw [moment_smul]
    by_cases h : a p = 0
    · simp [h]
    obtain ⟨hx,hz,_,_,hne'⟩ := hp h
    rw [rem_moment B hx hz hne']
    ring

end Elephant.Interpolation.Lift

namespace Elephant.Interpolation.Lift

variable {K L a : ℝ} {F G : SeqR}

theorem both (B : Bounds) (hF : Small K F) (hG : Small L G) :
    Small (8*K*L) (mix F G) ∧ Regular (8*K*L) (mix F G) := by
  obtain ⟨_,hf⟩ := input_small hF
  obtain ⟨_,hg⟩ := input_small hG
  exact pair_mix B hf hg (ae_of_all _ U_ae_ne)

theorem unit_left (B : Bounds) (hF : Small K F) (ha : |a| = 1) :
    Small (8*K) (mix (atom a) F) ∧ Regular (8*K) (mix (atom a) F) := by
  obtain ⟨_,hf⟩ := input_small hF
  simpa only [mul_one] using pair_mix B (input_atom ha) hf (ae_of_all _ U_ae_ne)

theorem opposite (B : Bounds) :
    Small 8 (mix (atom (-1)) (atom 1)) ∧ Regular 8 (mix (atom (-1)) (atom 1)) := by
  have hd : ∀ᵐ x ∂Measure.dirac (-1:ℝ), ∀ᵐ z ∂Measure.dirac (1:ℝ), x ≠ z := by
    simp only [ae_dirac_eq, eventually_pure]
    norm_num
  simpa only [mul_one] using pair_mix B (input_atom (by norm_num : |(-1:ℝ)| = 1))
    (input_atom (by norm_num : |(1:ℝ)| = 1)) hd

theorem zero_left (B : Bounds) (hF : Small K F) : Small (4*K) (mix (atom 0) F) := by
  obtain ⟨_,hf⟩ := input_small hF
  exact zero_mix B hf

theorem zero_one (B : Bounds) : Small 4 (mix (atom 0) (atom 1)) := by
  simpa only [mul_one] using zero_mix B (input_atom (by norm_num : |(1:ℝ)| = 1))

end Elephant.Interpolation.Lift
