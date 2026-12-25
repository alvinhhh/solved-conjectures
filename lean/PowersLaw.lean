import PowersRange
import Mathlib.Probability.CDF
import Mathlib.Analysis.Convex.Slope

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace PowerLaw

open Set Filter Real
open scoped Topology

open MeasureTheory ProbabilityTheory

/-- Ordinary CDF unimodality. An atom at the mode is allowed. -/
def Unimodal (μ : Measure ℝ) : Prop :=
  ∃ m : ℝ, ConvexOn ℝ (Iic m) (cdf μ) ∧ ConcaveOn ℝ (Ici m) (cdf μ)

theorem modal_cdf (μ : Measure ℝ) : Modal id (cdf μ) ↔ Unimodal μ := by
  have ex : ∃ a b, a < b ∧ 0 < chord id (cdf μ) a b := by
    obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot μ).eventually
      (eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num))).exists
    obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop μ).eventually
      (eventually_gt_nhds (show (1:ℝ)/2 < 1 by norm_num))).exists
    have ab : a < b := lt_of_not_ge fun e => (ha.trans hb).not_ge (monotone_cdf μ e)
    exact ⟨a, b, ab, div_pos (sub_pos.mpr (ha.trans hb)) (sub_pos.mpr ab)⟩
  obtain ⟨a,b,ab,hk⟩ := ex
  let k := chord id (cdf μ) a b
  have d : 0 < 2/k := div_pos (by norm_num) hk
  have cancel : k * (2/k) = 2 := by rw [mul_div_cancel₀ _ (show k ≠ 0 from hk.ne')]
  constructor
  · rintro (up|down|⟨m,up,down⟩)
    · have q := up a b (b+2/k) ab (by linarith)
      have u := (le_div_iff₀ (show 0 < b+2/k-b by linarith)).mp q
      rw [add_sub_cancel_left] at u
      change k * (2/k) ≤ _ at u
      linarith [cdf_nonneg μ b, cdf_le_one μ (b+2/k)]
    · have q := down (a-2/k) a b (by linarith) ab
      have u := (le_div_iff₀ (show 0 < a-(a-2/k) by linarith)).mp q
      rw [sub_sub_cancel] at u
      change k * (2/k) ≤ _ at u
      linarith [cdf_nonneg μ (a-2/k), cdf_le_one μ a]
    · exact ⟨m, convexOn_iff_slope_mono_adjacent.mpr
        ⟨convex_Iic _, fun _ _ _ _ h a' b' => up _ _ _ a' b' h⟩,
        concaveOn_iff_slope_anti_adjacent.mpr
        ⟨convex_Ici _, fun _ _ _ h _ a' b' => down _ _ _ a' b' h⟩⟩
  · rintro ⟨m, hu, hd⟩
    refine Or.inr (Or.inr ⟨m, ?_, ?_⟩)
    · intro x y z xy yz zm
      exact hu.slope_mono_adjacent (show x ∈ Iic m from (xy.trans yz).le.trans zm) zm xy yz
    · intro x y z xy yz mx
      exact hd.slope_anti_adjacent mx (show z ∈ Ici m from mx.trans (xy.trans yz).le) xy yz

theorem cdf_axis (μ : Measure ℝ) [IsProbabilityMeasure μ] {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    cdf (μ.map (axis r)) (axis r t) = cdf μ t := by
  have hm := (continuous_axis r).measurable
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def,
    Measure.map_apply hm measurableSet_Iic]
  have h : axis r ⁻¹' Iic (axis r t) = Iic t := by
    ext x
    exact (strict_axis hr).le_iff_le
  rw [h]

theorem axis_law (μ : Measure ℝ) [IsProbabilityMeasure μ] {r : ℝ} (hr : r ≠ 0) :
    Unimodal (μ.map (axis r)) ↔ Modal (axis r) (cdf μ) := by
  let ν := μ.map (axis r)
  have hv := strict_axis hr
  have he := cdf_axis μ hr
  rw [← modal_cdf]
  constructor
  · intro m
    exact mode_of_turn hv (continuous_axis r) (monotone_cdf μ) (cdf μ).right_continuous
      (restrict_turn hv he (modal_turn m))
  · intro m
    exact mode_of_turn strictMono_id continuous_id (monotone_cdf ν) (cdf ν).right_continuous
      (extend_turn hv (continuous_axis r) (monotone_cdf ν) (cdf_nonneg ν) (cdf_le_one ν)
        (tendsto_cdf_atBot μ) (tendsto_cdf_atTop μ) he (modal_turn m))

theorem mass_window (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) {h : ℝ} (hh : 0 < h) :
    window (cdf μ) h x = μ.real (Ioc x (x+h)) := by
  rw [window, cdf_eq_real, cdf_eq_real,
    ← measureReal_sdiff (Iic_subset_Iic.mpr (lt_add_of_pos_right x hh).le) measurableSet_Iic,
    Iic_sdiff_Iic]


end PowerLaw

#print axioms PowerLaw.Unimodal
#print axioms PowerLaw.modal_cdf
#print axioms PowerLaw.cdf_axis
#print axioms PowerLaw.axis_law
#print axioms PowerLaw.mass_window
