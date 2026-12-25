import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace CompoundPareto
open MeasureTheory Set
open scoped ENNReal

/-- The law of `U⁻¹` for `U` uniform on `(0, 1]`. -/
noncomputable def pareto : Measure ℝ :=
  (volume.restrict (Ioc (0:ℝ) 1)).map (fun u : ℝ => u⁻¹)

instance pareto_prob : IsProbabilityMeasure pareto := by
  have h : IsProbabilityMeasure (volume.restrict (Ioc (0:ℝ) 1)) := ⟨by simp⟩
  exact (Measure.isProbabilityMeasure_map_iff measurable_inv.aemeasurable).mpr h

private lemma preimage_of_lt {s : ℝ} (hs : s < 1) :
    (fun u : ℝ => u⁻¹) ⁻¹' Ioi s ∩ Ioc 0 1 = Ioc 0 1 := by
  refine inter_eq_right.mpr fun u hu => ?_
  exact hs.trans_le ((one_le_inv₀ hu.1).mpr hu.2)

private lemma preimage_of_le {s : ℝ} (hs : 1 ≤ s) :
    (fun u : ℝ => u⁻¹) ⁻¹' Ioi s ∩ Ioc 0 1 = Ioo 0 s⁻¹ := by
  have hs0 : 0 < s := one_pos.trans_le hs
  ext u
  constructor
  · rintro ⟨h, hu0, -⟩
    exact ⟨hu0, (lt_inv_comm₀ hs0 hu0).mp h⟩
  · rintro ⟨hu0, h⟩
    exact ⟨(lt_inv_comm₀ hs0 hu0).mpr h, hu0, h.le.trans (inv_le_one_of_one_le₀ hs)⟩

theorem pareto_tail (s : ℝ) : pareto.real (Ioi s) = (max 1 s)⁻¹ := by
  rw [pareto, map_measureReal_apply measurable_inv measurableSet_Ioi,
    measureReal_restrict_apply (measurable_inv measurableSet_Ioi)]
  rcases lt_or_ge s 1 with hs | hs
  · rw [preimage_of_lt hs, max_eq_left hs.le]
    simp
  · have hs0 : 0 ≤ s⁻¹ := inv_nonneg.mpr (zero_le_one.trans hs)
    rw [preimage_of_le hs, max_eq_right hs]
    simp [hs0]

private lemma measurable_tail (s : ℝ) : Measurable (fun x : ℝ => (max 1 (s - x))⁻¹) := by
  fun_prop

theorem conv_tail (s : ℝ) :
    (pareto ∗ pareto).real (Ioi s) = ∫ u : ℝ in Ioc (0 : ℝ) 1, (max 1 (s - u⁻¹))⁻¹ := by
  have hS : MeasurableSet ((fun z : ℝ × ℝ => z.1 + z.2) ⁻¹' Ioi s) :=
    measurable_add measurableSet_Ioi
  have hint : Integrable (((fun z : ℝ × ℝ => z.1 + z.2) ⁻¹' Ioi s).indicator (1 : ℝ × ℝ → ℝ))
      (pareto.prod pareto) := (integrable_const (1 : ℝ)).indicator hS
  have inner (x : ℝ) :
      ∫ y, ((fun z : ℝ × ℝ => z.1 + z.2) ⁻¹' Ioi s).indicator (1 : ℝ × ℝ → ℝ) (x, y) ∂pareto
        = (max 1 (s - x))⁻¹ := by
    rw [← pareto_tail, ← integral_indicator_one measurableSet_Ioi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [indicator, mem_preimage, mem_Ioi, sub_lt_iff_lt_add', Pi.one_apply]
  rw [Measure.conv, map_measureReal_apply measurable_add measurableSet_Ioi,
    ← integral_indicator_one hS, integral_prod _ hint]
  simp_rw [inner]
  exact integral_map measurable_inv.aemeasurable (measurable_tail s).aestronglyMeasurable


/-- Convolution powers of a measure on `ℝ`. -/
def powers (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => μ ∗ powers μ n

/-- The geometric compound of `μ` with parameter `q`. -/
def geom (μ : Measure ℝ) (q : ℝ) : Measure ℝ :=
  Measure.sum (fun k : ℕ => ENNReal.ofReal ((1 - q) * q ^ k) • powers μ k)

private theorem powers_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (powers μ n) := by
  induction n with
  | zero => exact Measure.dirac.isProbabilityMeasure
  | succ n ih =>
    have := ih
    show IsProbabilityMeasure (μ ∗ powers μ n)
    infer_instance

private theorem weights_tsum {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    ∑' k : ℕ, ENNReal.ofReal ((1 - q) * q ^ k) = 1 := by
  have hs : Summable (fun k : ℕ => (1 - q) * q ^ k) :=
    (summable_geometric_of_lt_one hq.le hq1).mul_left _
  have hnn : ∀ k : ℕ, 0 ≤ (1 - q) * q ^ k := fun k =>
    mul_nonneg (sub_nonneg.2 hq1.le) (pow_nonneg hq.le k)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs, tsum_mul_left,
    tsum_geometric_of_lt_one hq.le hq1, mul_inv_cancel₀ (sub_pos.2 hq1).ne',
    ENNReal.ofReal_one]

private theorem sum_split (f : ℕ → Measure ℝ) :
    Measure.sum f = f 0 + f 1 + f 2 + Measure.sum (fun k : ℕ => f (k + 3)) := by
  ext1 s hs
  simp only [Measure.add_apply, Measure.sum_apply _ hs]
  rw [← (ENNReal.summable (f := fun i : ℕ => f (i + 3) s)).sum_add_tsum_nat_add'
    (f := fun i : ℕ => f i s)]
  simp [Finset.sum_range_succ]

theorem geom_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] {q : ℝ} (hq : 0 < q)
    (hq1 : q < 1) : IsProbabilityMeasure (geom μ q) := by
  refine ⟨?_⟩
  have hp : ∀ k : ℕ, powers μ k univ = 1 := fun k =>
    (powers_prob μ k).measure_univ
  simp only [geom, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply, hp,
    smul_eq_mul, mul_one]
  exact weights_tsum hq hq1

theorem geom_split (μ : Measure ℝ) [IsProbabilityMeasure μ] {q : ℝ} (hq : 0 < q)
    (hq1 : q < 1) :
    ∃ R : Measure ℝ, IsFiniteMeasure R ∧
      geom μ q = ENNReal.ofReal (1 - q) • Measure.dirac (0 : ℝ)
        + ENNReal.ofReal ((1 - q) * q) • μ
        + ENNReal.ofReal ((1 - q) * q ^ 2) • (μ ∗ μ) + R := by
  have heq : geom μ q = ENNReal.ofReal (1 - q) • Measure.dirac (0 : ℝ)
        + ENNReal.ofReal ((1 - q) * q) • μ
        + ENNReal.ofReal ((1 - q) * q ^ 2) • (μ ∗ μ)
        + Measure.sum
          (fun k : ℕ => ENNReal.ofReal ((1 - q) * q ^ (k + 3)) • powers μ (k + 3)) := by
    have h1 : powers μ 1 = μ := by
      show μ ∗ Measure.dirac 0 = μ
      exact Measure.conv_dirac_zero μ
    have h2 : powers μ 2 = μ ∗ μ := by
      show μ ∗ powers μ 1 = μ ∗ μ
      rw [h1]
    have h0 : powers μ 0 = Measure.dirac 0 := rfl
    rw [geom, sum_split, h0, h1, h2, pow_zero, mul_one, pow_one]
  refine ⟨_, ?_, heq⟩
  have := geom_prob μ hq hq1
  exact isFiniteMeasure_of_le (geom μ q) (heq ▸ Measure.le_add_left le_rfl)


/-- On `0 < u ≤ 1/(s-1)` the integrand is identically `1`. -/
private theorem integrand_left {s u : ℝ} (hs : 2 ≤ s) (hu0 : 0 < u)
    (hu : u ≤ 1 / (s - 1)) : (max 1 (s - u⁻¹))⁻¹ = 1 := by
  have hs1 : 0 < s - 1 := by linarith
  have h1 : s - 1 ≤ u⁻¹ := by
    have h := inv_anti₀ hu0 hu
    rwa [one_div, inv_inv] at h
  rw [max_eq_left (by linarith), inv_one]

/-- For `1/(s-1) ≤ u` we have `0 < s u - 1`. -/
private theorem denom_pos {s u : ℝ} (hs : 2 ≤ s) (hu : 1 / (s - 1) ≤ u) :
    0 < s * u - 1 := by
  have hs1 : 0 < s - 1 := by linarith
  have h1 : 1 ≤ (s - 1) * u := by
    have h := mul_le_mul_of_nonneg_left hu hs1.le
    rwa [mul_one_div_cancel hs1.ne'] at h
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  nlinarith

/-- On `1/(s-1) ≤ u` the integrand is `u / (s u - 1)`. -/
private theorem integrand_right {s u : ℝ} (hs : 2 ≤ s) (hu : 1 / (s - 1) ≤ u) :
    (max 1 (s - u⁻¹))⁻¹ = u / (s * u - 1) := by
  have hs1 : 0 < s - 1 := by linarith
  have ha0 : 0 < 1 / (s - 1) := by positivity
  have hu0 : 0 < u := lt_of_lt_of_le ha0 hu
  have hd : 0 < s * u - 1 := denom_pos hs hu
  have h1 : u⁻¹ ≤ s - 1 := by
    have h := inv_anti₀ ha0 hu
    rwa [one_div, inv_inv] at h
  rw [max_eq_right (by linarith)]
  have hne : s - u⁻¹ ≠ 0 := by linarith
  have key : s - u⁻¹ = (s * u - 1) / u := by
    field_simp
  rw [key, inv_div]

/-- The primitive `u / s + log (s u - 1) / s²` of `u / (s u - 1)`. -/
private theorem hasDerivAt_primitive {s u : ℝ} (hs : 2 ≤ s) (hd : 0 < s * u - 1) :
    HasDerivAt (fun x : ℝ => x / s + Real.log (s * x - 1) / s ^ 2)
      (u / (s * u - 1)) u := by
  have hs0 : s ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ => s * x - 1) s u := by
    simpa using ((hasDerivAt_id u).const_mul s).sub_const 1
  have h2 : HasDerivAt (fun x : ℝ => Real.log (s * x - 1)) (s / (s * u - 1)) u :=
    h1.log hd.ne'
  have h3 : HasDerivAt (fun x : ℝ => x / s + Real.log (s * x - 1) / s ^ 2)
      (1 / s + s / (s * u - 1) / s ^ 2) u :=
    ((hasDerivAt_id' u).div_const s).add (h2.div_const (s ^ 2))
  have hd' : s * u - 1 ≠ 0 := hd.ne'
  have hD : (s * u - 1) * s ^ 2 ≠ 0 := mul_ne_zero hd' (pow_ne_zero 2 hs0)
  have e : u / (s * u - 1) = 1 / s + s / (s * u - 1) / s ^ 2 := by
    rw [div_div, div_add_div _ _ hs0 hD, div_eq_div_iff hd' (mul_ne_zero hs0 hD)]
    ring
  rw [e]
  exact h3

theorem tail_integral {s : ℝ} (hs : 2 ≤ s) :
    (∫ u : ℝ in Ioc (0 : ℝ) 1, (max 1 (s - u⁻¹))⁻¹) =
      2 / s + 2 * Real.log (s - 1) / s ^ 2 := by
  have hs0 : s ≠ 0 := by linarith
  have hs1 : 0 < s - 1 := by linarith
  have ha0 : 0 < 1 / (s - 1) := by positivity
  have ha1 : 1 / (s - 1) ≤ 1 := by
    rw [div_le_one hs1]; linarith
  -- the two pieces of the integrand
  have hL : EqOn (fun u : ℝ => (max 1 (s - u⁻¹))⁻¹) (fun _ => (1 : ℝ))
      (Ioc 0 (1 / (s - 1))) := fun u hu => integrand_left hs hu.1 hu.2
  have hR : EqOn (fun u : ℝ => (max 1 (s - u⁻¹))⁻¹) (fun u => u / (s * u - 1))
      (Ioc (1 / (s - 1)) 1) := fun u hu => integrand_right hs hu.1.le
  -- integrability of the explicit pieces
  have hcont : ContinuousOn (fun u : ℝ => u / (s * u - 1)) (Icc (1 / (s - 1)) 1) := by
    intro u hu
    have hd : s * u - 1 ≠ 0 := (denom_pos hs hu.1).ne'
    exact (continuousAt_id.div
      ((continuousAt_const.mul continuousAt_id).sub continuousAt_const) hd).continuousWithinAt
  have hRint : IntervalIntegrable (fun u : ℝ => u / (s * u - 1)) volume (1 / (s - 1)) 1 :=
    hcont.intervalIntegrable_of_Icc ha1
  have hLint' : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 (1 / (s - 1)) :=
    intervalIntegrable_const
  -- integrability of the integrand on the two pieces
  have hfL : IntervalIntegrable (fun u : ℝ => (max 1 (s - u⁻¹))⁻¹) volume 0 (1 / (s - 1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha0.le] at hLint' ⊢
    exact hLint'.congr_fun hL.symm measurableSet_Ioc
  have hfR : IntervalIntegrable (fun u : ℝ => (max 1 (s - u⁻¹))⁻¹) volume (1 / (s - 1)) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha1] at hRint ⊢
    exact hRint.congr_fun hR.symm measurableSet_Ioc
  -- the left piece
  have hIL : (∫ u in (0 : ℝ)..(1 / (s - 1)), (max 1 (s - u⁻¹))⁻¹) = 1 / (s - 1) := by
    rw [intervalIntegral.integral_of_le ha0.le, setIntegral_congr_fun measurableSet_Ioc hL,
      ← intervalIntegral.integral_of_le ha0.le, intervalIntegral.integral_const]
    simp
  -- the right piece
  have hIR : (∫ u in (1 / (s - 1))..(1 : ℝ), (max 1 (s - u⁻¹))⁻¹) =
      (1 / s + Real.log (s * 1 - 1) / s ^ 2) -
        (1 / (s - 1) / s + Real.log (s * (1 / (s - 1)) - 1) / s ^ 2) := by
    rw [intervalIntegral.integral_of_le ha1, setIntegral_congr_fun measurableSet_Ioc hR,
      ← intervalIntegral.integral_of_le ha1]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => x / s + Real.log (s * x - 1) / s ^ 2) (fun u hu => ?_) hRint
    rw [uIcc_of_le ha1] at hu
    exact hasDerivAt_primitive hs (denom_pos hs hu.1)
  have hlog : Real.log (s * (1 / (s - 1)) - 1) = -Real.log (s - 1) := by
    have h : s * (1 / (s - 1)) - 1 = (s - 1)⁻¹ := by
      have hne : s - 1 ≠ 0 := hs1.ne'
      field_simp
      ring
    rw [h, Real.log_inv]
  rw [← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals hfL hfR, hIL, hIR, hlog, mul_one]
  have hne : s - 1 ≠ 0 := hs1.ne'
  field_simp
  ring


private theorem add_real (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (s : Set ℝ) :
    (μ + ν).real s = μ.real s + ν.real s := by
  exact measureReal_add_apply

private theorem scale_real {a : ℝ} (ha : 0 ≤ a) (μ : Measure ℝ) (s : Set ℝ) :
    (ENNReal.ofReal a • μ).real s = a * μ.real s := by
  simp only [measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha]

private theorem first_three (μ ν Y R : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsFiniteMeasure R]
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : Y = ENNReal.ofReal a • Measure.dirac (0 : ℝ) + ENNReal.ofReal b • μ +
       ENNReal.ofReal c • (μ ∗ μ) + R) (s : Set ℝ) :
    a * ν.real s + b * (μ ∗ ν).real s + c * ((μ ∗ μ) ∗ ν).real s ≤ (Y ∗ ν).real s := by
  rw [he, Measure.add_conv, Measure.add_conv, Measure.add_conv, Measure.conv_smul_left,
    Measure.conv_smul_left, Measure.conv_smul_left, Measure.dirac_zero_conv]
  have h1 := ν.smul_finite (ENNReal.ofReal_ne_top (r := a))
  have h2 := (μ ∗ ν).smul_finite (ENNReal.ofReal_ne_top (r := b))
  have h3 := ((μ ∗ μ) ∗ ν).smul_finite (ENNReal.ofReal_ne_top (r := c))
  simp only [add_real, scale_real ha, scale_real hb, scale_real hc]
  exact le_add_of_nonneg_right measureReal_nonneg

/-- Retain all terms with at most two jumps, on both sides of the comparison. -/
theorem two_bounds (μ Y R : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure Y] [IsFiniteMeasure R]
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : Y = ENNReal.ofReal a • Measure.dirac (0 : ℝ) + ENNReal.ofReal b • μ +
       ENNReal.ofReal c • (μ ∗ μ) + R) (s : Set ℝ) :
    let d := (Measure.dirac (0 : ℝ)).real s
    (a*d + b*μ.real s + c*(μ ∗ μ).real s ≤ Y.real s) ∧
    (a^2*d + 2*a*b*μ.real s + (2*a*c+b^2)*(μ ∗ μ).real s ≤ (Y ∗ Y).real s) := by
  have h1 := first_three μ (Measure.dirac 0) Y R ha hb hc he s
  simp only [Measure.conv_dirac_zero] at h1
  have h2 := first_three μ μ Y R ha hb hc he s
  rw [Measure.conv_comm Y μ] at h2
  have h3 := first_three μ (μ ∗ μ) Y R ha hb hc he s
  rw [Measure.conv_comm Y (μ ∗ μ)] at h3
  have k2 : a * μ.real s + b * (μ ∗ μ).real s ≤ (μ ∗ Y).real s :=
    (le_add_of_nonneg_right (mul_nonneg hc measureReal_nonneg)).trans h2
  have k3 : a * (μ ∗ μ).real s ≤ ((μ ∗ μ) ∗ Y).real s :=
    (le_add_of_nonneg_right (mul_nonneg hb measureReal_nonneg)).trans
      ((le_add_of_nonneg_right (mul_nonneg hc measureReal_nonneg)).trans h3)
  refine ⟨h1, ?_⟩
  refine le_trans ?_ (first_three μ Y Y R ha hb hc he s)
  linarith only [mul_le_mul_of_nonneg_left h1 ha,
    mul_le_mul_of_nonneg_left k2 hb, mul_le_mul_of_nonneg_left k3 hc]

private lemma logs : (41 : ℝ) / 100 ≤ 4 * Real.log 15 - 3 * Real.log 31 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 31^3 / 15^4 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h
  norm_num at h
  linarith

theorem bounds_separated :
    let p : ℝ := 9999 / 10000
    let q : ℝ := 1 / 10000
    1 - (p^2 + 2*p*(p*q)*(1-1/32) +
      (2*p*(p*q^2) + (p*q)^2)*(1-(2/32 + 2 * Real.log 31 / 32^2))) <
      p*q*(1/16) + p*q^2*(2/16 + 2*Real.log 15 / 16^2) := by
  dsimp only
  linarith only [logs, Real.log_nonneg (show (1:ℝ) ≤ 31 by norm_num)]


def profile (μ : Measure ℝ) (x : ℝ) := μ.real (Ioi x⁻¹)

private lemma profile_eq {x : ℝ} (hx : 0 < x) : profile pareto x = min x 1 := by
  rw [profile, pareto_tail]
  rcases le_total x 1 with h | h
  · rw [max_eq_right ((one_le_inv₀ hx).mpr h), inv_inv, min_eq_left h]
  · rw [max_eq_left (inv_le_one_of_one_le₀ h), inv_one, min_eq_right h]

/-- Membership of the jump law in both classes, with a nontrivial tail value. -/
theorem jump_conditions :
    pareto.real (Ioi 0) = 1 ∧ pareto.real (Ioi 2) = 1/2 ∧
    ConcaveOn ℝ (Ioi 0) (profile pareto) ∧
    ∀ x y : ℝ, 0 < x → 0 < y → profile pareto (x+y) ≤ profile pareto x + profile pareto y := by
  refine ⟨by norm_num [pareto_tail], by norm_num [pareto_tail], ⟨convex_Ioi _, ?_⟩, ?_⟩
  · intro x hx y hy a b ha hb h
    have hz := (convex_Ioi (𝕜 := ℝ) (0 : ℝ)) hx hy ha hb h
    rw [profile_eq hx, profile_eq hy, profile_eq hz]
    simp only [smul_eq_mul]
    apply le_min
    · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
    · have h1 := mul_le_mul_of_nonneg_left (min_le_right x 1) ha
      have h2 := mul_le_mul_of_nonneg_left (min_le_right y 1) hb
      linarith
  · intro x y hx hy
    rw [profile_eq (add_pos hx hy), profile_eq hx, profile_eq hy]
    rcases le_total 1 x with h | h
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (le_add_of_nonneg_right (le_min hy.le zero_le_one))
    · rw [min_eq_left h]
      rcases le_total 1 y with h' | h'
      · rw [min_eq_right h']
        exact (min_le_right _ _).trans (le_add_of_nonneg_left hx.le)
      · rw [min_eq_left h']
        exact min_le_left _ _

private lemma cdf_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    μ.real (Iic s) = 1 - μ.real (Ioi s) := by
  have h := measureReal_add_measureReal_compl (μ := μ) (measurableSet_Ioi (a := s))
  rw [compl_Ioi, measureReal_def μ univ, measure_univ, ENNReal.toReal_one] at h
  linarith

/-- A geometric count with ratio 1/10000, i.e. negative binomial shape one. -/
theorem counterexample :
    let Y := geom pareto (1/10000)
    IsProbabilityMeasure Y ∧ (Y ∗ Y).real (Ioi 32) < Y.real (Ioi 16) := by
  let q : ℝ := 1/10000
  let p := 1-q
  have hq : 0 < q := by norm_num [q]
  have hq1 : q < 1 := by norm_num [q]
  have hp : 0 ≤ p := (sub_pos.mpr hq1).le
  let Y := geom pareto q
  have hY : IsProbabilityMeasure Y := geom_prob pareto hq hq1
  obtain ⟨R,hR,he⟩ := geom_split pareto hq hq1
  have hs := two_bounds pareto Y R hp (mul_nonneg hp hq.le)
    (mul_nonneg hp (sq_nonneg q)) he
  have hL := (hs (Ioi 16)).1
  have hU := (hs (Iic 32)).2
  have h0 : (Measure.dirac (0 : ℝ)).real (Ioi 16) = 0 := by
    simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi]
  have h1 : (Measure.dirac (0 : ℝ)).real (Iic 32) = 1 := by
    simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
  rw [h0, pareto_tail, conv_tail, tail_integral (by norm_num)] at hL
  rw [h1, cdf_tail pareto, cdf_tail (pareto ∗ pareto), cdf_tail (Y ∗ Y),
      pareto_tail, conv_tail, tail_integral (by norm_num)] at hU
  have h := bounds_separated
  norm_num [p,q] at hL hU h
  refine ⟨hY, ?_⟩
  change (Y ∗ Y).real (Ioi 32) < Y.real (Ioi 16)
  linarith only [hL,hU,h]

end CompoundPareto

#print axioms CompoundPareto.pareto
#print axioms CompoundPareto.pareto_prob
#print axioms CompoundPareto.pareto_tail
#print axioms CompoundPareto.conv_tail
#print axioms CompoundPareto.powers
#print axioms CompoundPareto.geom
#print axioms CompoundPareto.geom_prob
#print axioms CompoundPareto.geom_split
#print axioms CompoundPareto.tail_integral
#print axioms CompoundPareto.two_bounds
#print axioms CompoundPareto.bounds_separated
#print axioms CompoundPareto.profile
#print axioms CompoundPareto.jump_conditions
#print axioms CompoundPareto.counterexample
