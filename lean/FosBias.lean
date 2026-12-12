import FosNarrow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Integrating the deterministic quadratic error using only marginal moments. -/

namespace Fos
open MeasureTheory
noncomputable section

private theorem raw_bounds {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    1 ≤ raw z ∧ raw z ≤ 2 := by
  unfold raw eps
  constructor <;> linarith only [hz.1, hz.2]

private theorem ratio_bounds {z b n : ℝ} (hn : 1 ≤ n)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (hb : 1 ≤ b) :
    0 ≤ raw z / (n*b) ∧ raw z / (n*b) ≤ 2 := by
  have hd := one_le_mul_of_one_le_of_one_le hn hb
  have hp := zero_le_one.trans (raw_bounds hz).1
  exact ⟨div_nonneg hp (zero_le_one.trans hd), (div_le_self hp hd).trans (raw_bounds hz).2⟩

private def major (n z y : ℝ) : ℝ :=
  (n/2+1)*eps/raw (1/2) * (z-1/2) -
  (n+1)*eps/raw (1/2) * (y-1/2) +
  6*(n+1)*eps^2*((z-1/2)^2+(y-1/2)^2)

private theorem major_eq (n z y : ℝ) :
    major n z y = (n*(mix z-raw y) + (raw z-raw y))/raw (1/2) +
      6*(n+1)*eps^2*((z-1/2)^2+(y-1/2)^2) := by
  unfold major mix raw
  ring

private theorem numerical (n u v : ℝ) (hn : 1 ≤ n) (hu : u ≤ 1/n) (hv : v ≤ 1/n) :
    (n/2+1)*eps/raw (1/2) * (n/(2*(n+1))-1/2) -
    (n+1)*eps/raw (1/2) * (1/2-1/2) + 6*(n+1)*eps^2*(u+v) ≤ -(eps/32) := by
  have hn' : 0 < n := zero_lt_one.trans_le hn
  have hmain : (n/2+1)*eps/raw (1/2) * (n/(2*(n+1))-1/2) ≤ -(eps/16) := by
    norm_num [raw, eps]
    field_simp
    linarith only [hn]
  have hvar : (n+1)*(u+v) ≤ 4 := by
    refine (mul_le_mul_of_nonneg_left (add_le_add hu hv)
      (show 0 ≤ n+1 by positivity)).trans ?_
    field_simp
    linarith only [hn]
  rw [sub_self, mul_zero, sub_zero]
  refine (add_le_add hmain (show 6*(n+1)*eps^2*(u+v) ≤ 24*eps^2 by
    linarith only [mul_le_mul_of_nonneg_left hvar (sq_nonneg eps)])).trans ?_
  norm_num [eps]

variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

private theorem bounded_integrable {f : Ω → ℝ} (hf : Measurable f) (C : ℝ)
    (hb : ∀ᵐ i ∂P, |f i| ≤ C) : Integrable f P := by
  refine (integrable_const C).mono' hf.aestronglyMeasurable ?_
  simpa only [Real.norm_eq_abs] using hb

private theorem unit_integrable {z : Ω → ℝ} (hz : Measurable z)
    (hzb : ∀ᵐ i ∂P, z i ∈ Set.Icc (0:ℝ) 1) :
    Integrable z P ∧ Integrable (fun i => (z i - 1/2)^2) P := by
  constructor
  · refine bounded_integrable P hz 1 ?_
    filter_upwards [hzb] with i hi
    rw [abs_of_nonneg hi.1]
    exact hi.2
  · refine bounded_integrable P ((hz.sub_const (1/2)).pow_const 2) 1 ?_
    filter_upwards [hzb] with i hi
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith only [mul_nonneg hi.1 (sub_nonneg.mpr hi.2)]

theorem prediction_integrable (n : ℝ) (hn : 1 ≤ n) (z : Ω → ℝ) (hz : Measurable z)
    (hzb : ∀ᵐ i ∂P, z i ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun i => raw (z i)/(n*mix (z i))) P := by
  have hx : Measurable (fun i => raw (z i)) := (hz.const_mul eps).const_add 1
  have hm : Measurable (fun i => mix (z i)) := (hx.add_const (raw (1/2))).div_const 2
  refine bounded_integrable P (hx.div (hm.const_mul n)) 2 ?_
  filter_upwards [hzb] with i hi
  have hmi : 1 ≤ mix (z i) := by
    unfold mix
    linarith only [(raw_bounds hi).1, (raw_bounds (z := 1/2) ⟨by norm_num, by norm_num⟩).1]
  obtain ⟨h₁, h₂⟩ := ratio_bounds hn hi hmi
  rw [abs_of_nonneg h₁]
  exact h₂

theorem bias_integrable (n : ℝ) (hn : 1 ≤ n) (z y : Ω → ℝ)
    (hz : Measurable z) (hy : Measurable y)
    (hzb : ∀ᵐ i ∂P, z i ∈ Set.Icc (0:ℝ) 1)
    (hyb : ∀ᵐ i ∂P, y i ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun i => let w := raw (z i)/(n*raw (y i));
      n^2*(w + w^2 - w/n - raw (z i)/(n*mix (z i)))) P := by
  let w := fun i => raw (z i)/(n*raw (y i))
  let v := fun i => raw (z i)/(n*mix (z i))
  have hx : Measurable (fun i => raw (z i)) := (hz.const_mul eps).const_add 1
  have hA : Measurable (fun i => raw (y i)) := (hy.const_mul eps).const_add 1
  have hm : Measurable (fun i => mix (z i)) := (hx.add_const (raw (1/2))).div_const 2
  have hw : Measurable w := hx.div (hA.const_mul n)
  have hv : Measurable v := hx.div (hm.const_mul n)
  have hw' : Integrable (fun i => w i + (w i)^2 - w i/n - v i) P := by
    refine bounded_integrable P
      (((hw.add (hw.pow_const 2)).sub (hw.div_const n)).sub hv) 8 ?_
    filter_upwards [hzb, hyb] with i hi hj
    have hmi : 1 ≤ mix (z i) := by
      unfold mix
      linarith only [(raw_bounds hi).1, (raw_bounds (z := 1/2) ⟨by norm_num, by norm_num⟩).1]
    have hw₁ : 0 ≤ w i ∧ w i ≤ 2 := ratio_bounds hn hi (raw_bounds hj).1
    have hv₁ : 0 ≤ v i ∧ v i ≤ 2 := ratio_bounds hn hi hmi
    have hb := div_le_self hw₁.1 hn
    have ha := div_nonneg hw₁.1 (zero_le_one.trans hn)
    have hs := pow_le_pow_left₀ hw₁.1 hw₁.2 2
    apply abs_le.mpr
    constructor <;> linarith only [hw₁.1, hw₁.2, hv₁.1, hv₁.2, hb, ha, hs, sq_nonneg (w i)]
  exact hw'.const_mul (n^2)

theorem bias (n : ℝ) (hn : 1 ≤ n) (z y : Ω → ℝ)
    (hz : Measurable z) (hy : Measurable y)
    (hzb : ∀ᵐ i ∂P, z i ∈ Set.Icc (0:ℝ) 1)
    (hyb : ∀ᵐ i ∂P, y i ∈ Set.Icc (0:ℝ) 1)
    (hzm : (∫ i, z i ∂P) = n / (2*(n+1))) (hym : (∫ i, y i ∂P) = 1/2)
    (hzv : (∫ i, (z i - 1/2)^2 ∂P) ≤ 1/n)
    (hyv : (∫ i, (y i - 1/2)^2 ∂P) ≤ 1/n) :
    (∫ i, (let w := raw (z i)/(n * raw (y i)); n^2*(w + w^2 - w/n - raw (z i)/(n*mix (z i)))) ∂P)
      ≤ -(eps/32) := by
  obtain ⟨hz₁, hz₂⟩ := unit_integrable P hz hzb
  obtain ⟨hy₁, hy₂⟩ := unit_integrable P hy hyb
  have hconst : Integrable (fun _ : Ω => (1/2 : ℝ)) P := integrable_const _
  have hx := (hz₁.sub' hconst).const_mul ((n/2+1)*eps/raw (1/2))
  have hA := (hy₁.sub' hconst).const_mul ((n+1)*eps/raw (1/2))
  have hV : Integrable (fun i => 6*(n+1)*eps^2*((z i-1/2)^2+(y i-1/2)^2)) P :=
    (hz₂.add hy₂).const_mul (6*(n+1)*eps^2)
  have hg : Integrable (fun i => major n (z i) (y i)) P := (hx.sub' hA).add hV
  refine (integral_mono_ae (bias_integrable P n hn z y hz hy hzb hyb) hg ?_).trans ?_
  · filter_upwards [hzb, hyb] with i hi hj
    rw [major_eq]
    exact narrow n _ _ hn hi hj
  · unfold major
    rw [integral_add (hx.sub' hA) hV, integral_sub hx hA, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_sub hz₁ hconst,
      integral_sub hy₁ hconst, integral_add hz₂ hy₂, integral_const, hzm, hym]
    simpa only [probReal_univ, one_smul] using numerical n _ _ hn hzv hyv

end
end Fos

#print axioms Fos.prediction_integrable
#print axioms Fos.bias_integrable
#print axioms Fos.bias
