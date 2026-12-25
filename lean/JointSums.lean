import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.UpperLower.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace JointSums
open MeasureTheory Set
open scoped ENNReal

/-- The Lomax distribution with scale c, obtained from a uniform variate. -/
def lomax (c : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc (0 : ℝ) 1)).map (fun u : ℝ => c * (u⁻¹ - 1))

private lemma measurable_transform (c : ℝ) : Measurable (fun u : ℝ => c * (u⁻¹ - 1)) := by
  fun_prop

instance lomax_prob (c : ℝ) : IsProbabilityMeasure (lomax c) := by
  have h : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  exact (Measure.isProbabilityMeasure_map_iff (measurable_transform c).aemeasurable).mpr h

private lemma scaled_iff {c t u : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (hu : 0 < u) :
    t < c * (u⁻¹-1) ↔ u < c / (t+c) := by
  rw [lt_div_iff₀ (add_pos_of_nonneg_of_pos ht hc), ← mul_lt_mul_iff_left₀ hu]
  rw [show c * (u⁻¹-1) * u = c - c*u by field_simp]
  constructor <;> intro h <;> linarith only [h]

theorem lomax_tail {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    (lomax c).real (Ioi t) = c / (t+c) := by
  have htc := add_pos_of_nonneg_of_pos ht hc
  have hu : c / (t+c) ≤ 1 := (div_le_one htc).mpr (le_add_of_nonneg_left ht)
  have hpre : (fun u : ℝ => c * (u⁻¹-1)) ⁻¹' Ioi t ∩ Ioc 0 1 = Ioo 0 (c / (t+c)) := by
    ext u
    constructor
    · rintro ⟨h, hu0, -⟩
      exact ⟨hu0, (scaled_iff hc ht hu0).mp h⟩
    · rintro ⟨hu0, h⟩
      exact ⟨(scaled_iff hc ht hu0).mpr h, hu0, h.le.trans hu⟩
  rw [lomax, map_measureReal_apply (measurable_transform c) measurableSet_Ioi,
    measureReal_restrict_apply (measurable_transform c measurableSet_Ioi), hpre]
  simp [(div_pos hc htc).le]

/-- A mixture with two positive scales. -/
def law : Measure ℝ :=
  ENNReal.ofReal (1/2) • lomax (1/10000) + ENNReal.ofReal (1/2) • lomax 1

instance law_prob : IsProbabilityMeasure law := by
  constructor
  simp only [law, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma scaled_real (μ : Measure ℝ) (s : Set ℝ) :
    (ENNReal.ofReal (1/2) • μ).real s = (1/2) * μ.real s := by
  simp only [measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (show (0:ℝ) ≤ 1/2 by norm_num)]

theorem tail {t : ℝ} (ht : 0 ≤ t) :
    law.real (Ioi t) = (1/2)*((1/10000)/(t+1/10000)) + (1/2)*(1/(t+1)) := by
  have h1 := (lomax (1/10000)).smul_finite (ENNReal.ofReal_ne_top (r := 1/2))
  have h2 := (lomax 1).smul_finite (ENNReal.ofReal_ne_top (r := 1/2))
  rw [law, measureReal_add_apply, scaled_real, scaled_real, lomax_tail (by norm_num) ht,
      lomax_tail (by norm_num) ht]

theorem cdf {t : ℝ} (ht : 0 ≤ t) :
    law.real (Iic t) = (1/2)*(t/(t+1/10000)) + (1/2)*(t/(t+1)) := by
  rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ, tail ht]
  have h1 : 0 < t + 1/10000 := by positivity
  have h2 : 0 < t + 1 := by positivity
  field_simp
  ring

private def kernel (c x : ℝ) := c * x / (1 + c * x)

private lemma support {c : ℝ} (hc : 0 < c) {z x : ℝ} (hz : 0 < z) (hx : 0 < x) :
    kernel c x ≤ kernel c z + (c / (1+c*z)^2) * (x-z) := by
  have h : 0 < 1+c*z := by positivity
  have k : 0 < 1+c*x := by positivity
  have he : kernel c z + (c / (1+c*z)^2) * (x-z) - kernel c x =
      (c * (x-z))^2 / ((1+c*z)^2 * (1+c*x)) := by
    unfold kernel
    field_simp
    ring
  exact sub_nonneg.mp (he.symm ▸ (by positivity : 0 ≤ (c * (x-z))^2 / ((1+c*z)^2 * (1+c*x))))

private lemma kernel_concave {c : ℝ} (hc : 0 < c) : ConcaveOn ℝ (Ioi 0) (kernel c) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb h
  have hz := (convex_Ioi (𝕜 := ℝ) (0:ℝ)) hx hy ha hb h
  simp only [smul_eq_mul, mem_Ioi] at hz hx hy ⊢
  let z := a*x + b*y
  have hx' := mul_le_mul_of_nonneg_left (support hc hz hx) ha
  have hy' := mul_le_mul_of_nonneg_left (support hc hz hy) hb
  have hv := congrArg (fun u : ℝ => u * (kernel c z - (c / (1+c*z)^2) * z)) h
  dsimp only [z] at hv
  linarith only [hx', hy', hv]

private lemma profile_eq {x : ℝ} (hx : 0 < x) :
    law.real (Ioi x⁻¹) = (1/2) * kernel (1/10000) x + (1/2) * kernel 1 x := by
  have h {c : ℝ} (hc : 0 < c) : c / (x⁻¹ + c) = kernel c x := by
    unfold kernel
    field_simp
  rw [tail (inv_pos.mpr hx).le, h (by norm_num : (0:ℝ)<1/10000), h one_pos]

/-- Positivity, nondegeneracy, and the concavity required in Definition 2.2. -/
theorem in_class :
    law.real (Iic 0) = 0 ∧ 0 < law.real (Iic 1) ∧ law.real (Iic 1) < 1 ∧
    ConcaveOn ℝ (Ioi 0) (fun x : ℝ => law.real (Ioi x⁻¹)) := by
  refine ⟨by norm_num [cdf], by norm_num [cdf], by norm_num [cdf], convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb h
  have hz := (convex_Ioi (𝕜 := ℝ) (0:ℝ)) hx hy ha hb h
  have h1 := (kernel_concave (by norm_num : (0:ℝ)<1/10000)).2 hx hy ha hb h
  have h2 := (kernel_concave one_pos).2 hx hy ha hb h
  change a • law.real (Ioi x⁻¹) + b • law.real (Ioi y⁻¹) ≤ law.real (Ioi (a • x + b • y)⁻¹)
  rw [profile_eq hx, profile_eq hy, profile_eq hz]
  simp only [smul_eq_mul] at h1 h2 ⊢
  linarith only [h1, h2]

/-- The two successive sums, in the order used in the two-variable reduction. -/
def sums (a : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (a*z.1, a*z.1 + (1-a)*z.2)

/-- The lower-set formulation of the usual stochastic order under iid sampling. -/
def Ordered (a b : ℝ) : Prop :=
  ∀ D : Set (ℝ × ℝ), MeasurableSet D → IsLowerSet D →
  (law.prod law).real (sums b ⁻¹' D) ≤ (law.prod law).real (sums a ⁻¹' D)

private theorem rectangle (r s : ℝ) :
    (law.prod law).real (Iic r ×ˢ Iic s) = law.real (Iic r) * law.real (Iic s) := by
  simp only [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]

/-- Bounds on the two rectangle probabilities differ by more than 27/10000. -/
theorem gap :
    let D : Set (ℝ × ℝ) := Iic (1/100) ×ˢ Iic 1
    (law.prod law).real (sums (1/4) ⁻¹' D) + 27/10000 <
      (law.prod law).real (sums (1/3) ⁻¹' D) := by
  let D : Set (ℝ × ℝ) := Iic (1/100) ×ˢ Iic 1
  have hA : sums (1/4) ⁻¹' D ⊆ (Iic (1/25) ×ˢ Iic (4/3)) ∪ (Iic 0 ×ˢ univ) := by
    rintro ⟨x,y⟩ ⟨h,k⟩
    change (1:ℝ)/4*x ≤ 1/100 at h
    change (1:ℝ)/4*x + (1-1/4)*y ≤ 1 at k
    rcases le_total x 0 with hx | hx
    · exact Or.inr ⟨hx, mem_univ _⟩
    · exact Or.inl ⟨show x ≤ 1/25 by linarith, show y ≤ 4/3 by linarith⟩
  have hB : (Iic (3/100) ×ˢ Iic (297/200)) ⊆ sums (1/3) ⁻¹' D := by
    rintro ⟨x,y⟩ ⟨h,k⟩
    change x ≤ 3/100 at h
    change y ≤ 297/200 at k
    exact ⟨show (1:ℝ)/3*x ≤ 1/100 by linarith, show (1:ℝ)/3*x+(1-1/3)*y ≤ 1 by linarith⟩
  have hU := (measureReal_mono (μ := law.prod law) hA).trans (measureReal_union_le _ _)
  have hL := measureReal_mono (μ := law.prod law) hB
  have hZ : (law.prod law).real (Iic 0 ×ˢ univ) = 0 := by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
      ← measureReal_def, in_class.1, zero_mul]
  rw [hZ, add_zero, rectangle, cdf (by norm_num), cdf (by norm_num)] at hU
  rw [rectangle, cdf (by norm_num), cdf (by norm_num)] at hL
  refine lt_of_lt_of_le ?_ hL
  refine lt_of_le_of_lt (add_le_add_left hU _) ?_
  norm_num

theorem counterexample :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1-b ∧ 1-b < 1-a ∧ ¬ Ordered a b := by
  refine ⟨1/4, 1/3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro h
  have H := h (Iic (1/100) ×ˢ Iic 1) (measurableSet_Iic.prod measurableSet_Iic)
    ((isLowerSet_Iic _).prod (isLowerSet_Iic _))
  have G := gap
  dsimp only at G
  linarith only [H,G]

end JointSums

#print axioms JointSums.lomax
#print axioms JointSums.lomax_prob
#print axioms JointSums.lomax_tail
#print axioms JointSums.law
#print axioms JointSums.law_prob
#print axioms JointSums.tail
#print axioms JointSums.cdf
#print axioms JointSums.in_class
#print axioms JointSums.sums
#print axioms JointSums.Ordered
#print axioms JointSums.gap
#print axioms JointSums.counterexample
