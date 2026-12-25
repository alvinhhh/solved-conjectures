import PowersLaw

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace PowerLaw

open Set Filter Real
open scoped Topology

open MeasureTheory ProbabilityTheory

private theorem of_limit {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (h : ∀ t, OneTurn id (F t)) (lim : ∀ x, Tendsto (fun t => F t x) (𝓝[>] 0) (𝓝 (G x))) :
    OneTurn id G := by
  have sec (a b : ℝ) : Tendsto (fun t => chord id (F t) a b) (𝓝[>] (0:ℝ))
      (𝓝 (chord id G a b)) := ((lim b).sub (lim a)).div_const _
  intro a b c d e f ab bc cd de ef bad
  by_contra! up
  obtain ⟨t, first, last⟩ := ((Tendsto.eventually_lt (sec b c) (sec a b) bad).and
    (Tendsto.eventually_lt (sec d e) (sec e f) up)).exists
  exact last.not_ge (h t ab bc cd de ef first)

private theorem reversed {G : ℝ → ℝ} (ht : OneTurn id G) (s : ℝ) :
    OneTurn id (fun x => 1-G (-(x+s))) := by
  have eq (a b : ℝ) : chord id (fun x => 1-G (-(x+s))) a b =
      chord id G (-(b+s)) (-(a+s)) := by
    unfold chord
    dsimp
    congr 1 <;> ring
  intro a b c d e f ab bc cd de ef bad
  rw [eq, eq] at bad ⊢
  by_contra! up
  exact bad.not_ge (ht (by linarith : -(f+s) < -(e+s)) (by linarith : -(e+s) < -(d+s))
    (by linarith : -(d+s) ≤ -(c+s)) (by linarith : -(c+s) < -(b+s))
    (by linarith : -(b+s) < -(a+s)) up)

private theorem reflected_limit (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    Tendsto (fun s => 1-cdf μ (-(x+s))) (𝓝[>] (0:ℝ))
      (𝓝 (cdf (μ.map (fun w => -w)) x)) := by
  let ν := μ.map (fun w => -w)
  have hm (t : ℝ) : cdf ν t = μ.real (Ici (-t)) := by
    rw [cdf_eq_real, measureReal_def, measureReal_def]
    unfold ν
    rw [Measure.map_apply measurable_neg measurableSet_Iic]
    have eq : (fun w : ℝ => -w) ⁻¹' Iic t = Ici (-t) := by
      ext y
      simp only [mem_preimage, mem_Iic, mem_Ici]
      constructor <;> intro h <;> linarith
    rw [eq]
  have hi : Tendsto (fun s => cdf ν (x+s)) (𝓝[>] (0:ℝ)) (𝓝 (cdf ν x)) := by
    refine ((cdf ν).right_continuous x).tendsto.comp ?_
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have t : Tendsto (fun s => x+s) (𝓝 (0:ℝ)) (𝓝 (x+0)) :=
        (continuous_const.add continuous_id).tendsto 0
      rw [add_zero] at t
      exact t.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (lt_add_of_pos_right x (show 0 < s from hs)).le
  have comp (t : ℝ) : 1 - cdf μ t = μ.real (Ioi t) := by
    rw [cdf_eq_real, ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=cdf ν x)) hi
  · filter_upwards [self_mem_nhdsWithin] with s hs
    change 0 < s at hs
    rw [hm, comp]
    exact measureReal_mono (fun y hy => show -(x+s) < y by
      change -x ≤ y at hy
      linarith)
  · filter_upwards with s
    rw [hm, comp]
    exact measureReal_mono Ioi_subset_Ici_self

theorem unimodal_reflect {μ : Measure ℝ} [IsProbabilityMeasure μ] (hu : Unimodal μ) :
    Unimodal (μ.map (fun x => -x)) := by
  let ν := μ.map (fun x => -x)
  apply (modal_cdf ν).mp
  exact mode_of_turn strictMono_id continuous_id (monotone_cdf ν) (cdf ν).right_continuous
    (of_limit (reversed (modal_turn ((modal_cdf μ).mpr hu))) (reflected_limit μ))

theorem reflect_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Unimodal (μ.map (fun x => -x)) ↔ Unimodal μ := by
  refine ⟨fun h => ?_, unimodal_reflect⟩
  have t := unimodal_reflect h
  rw [Measure.map_map measurable_neg measurable_neg] at t
  simpa [Function.comp_def] using t


end PowerLaw

#print axioms PowerLaw.unimodal_reflect
#print axioms PowerLaw.reflect_iff
