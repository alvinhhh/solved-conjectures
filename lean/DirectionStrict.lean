import DirectionLower
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CriticalDirection
open Set Filter Topology

private theorem direction_pos {c x y : ℝ} (hc : Feasible c) (hc' : c ≤ 0)
    (hx : 0 < x) (hxy : x < y) : 0 < L c x y := by
  rcases le_total (first y x) 0 with h | h
  · exact add_pos_of_pos_of_nonneg (first_pos hx hxy.le)
      (mul_nonneg_of_nonpos_of_nonpos hc' h)
  · exact (minus_one hx hxy).trans_le
      (add_le_add_right (mul_le_mul_of_nonneg_right (feasible_lower hc) h) _)

private theorem phi_large {x y k : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hkx : k + 1 < x) (hky : k + 1 < y) : k < phi x y := by
  have bound (u : ℝ) (hu : 0 < u) : 1 ≤ F u := by
    apply (le_div_iff₀ hu).mpr
    linarith [Real.add_one_le_exp u]
  apply (lt_div_iff₀ (add_pos (F_pos hx) (F_pos hy))).mpr
  linarith only [bound x hx, bound y hy, mul_lt_mul_of_pos_right hkx (F_pos hy),
    mul_lt_mul_of_pos_right hky (F_pos hx)]

private theorem line_analytic {c x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) :
    AnalyticOnNhd ℝ (fun t => phi (x+t) (y+c*t)) (Ioi 0) := by
  intro t ht
  have X : AnalyticAt ℝ (fun z => x + z) t := by fun_prop
  have Y : AnalyticAt ℝ (fun z => y + c*z) t := by fun_prop
  have hX := add_pos hx (mem_Ioi.mp ht)
  have hY := add_pos hy (mul_pos hc (mem_Ioi.mp ht))
  have a : AnalyticAt ℝ (fun z => F (x + z)) t := by
    unfold F
    fun_prop (disch := exact hX.ne')
  have b : AnalyticAt ℝ (fun z => F (y + c*z)) t := by
    unfold F
    fun_prop (disch := exact hY.ne')
  exact (((Y.mul a).add (X.mul b)).sub (analyticAt_const (v := 2))).div
    (a.add b) (add_pos (F_pos hX) (F_pos hY)).ne'

private theorem line_not_constant {c x y h k : ℝ} (hc : 0 < c) (hx : 0 < x)
    (hy : 0 < y) (hh : 0 < h) (heq : ∀ t ∈ Icc 0 h, phi (x+t) (y+c*t) = k) :
    False := by
  obtain ⟨z, hz, hz'⟩ := exists_between hh
  have local_eq : (fun t => phi (x+t) (y+c*t)) =ᶠ[𝓝 z] (fun _ => k) :=
    (eventually_mem_set.mpr (Ioo_mem_nhds hz hz')).mono fun t ht => heq t ⟨ht.1.le, ht.2.le⟩
  have global_eq := (line_analytic hc hx hy).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const isPreconnected_Ioi hz local_eq
  obtain ⟨t, ht⟩ := exists_gt (max 0 (max (k + 1 - x) ((k + 1 - y) / c)))
  obtain ⟨ht₀, ht₁, ht₂⟩ := (max_lt_iff.mp ht).imp_right max_lt_iff.mp
  have ht₃ := (div_lt_iff₀ hc).mp ht₂
  exact (phi_large (add_pos hx ht₀) (add_pos hy (mul_pos hc ht₀))
    (k := k) (by linarith) (by linarith)).ne' (global_eq ht₀)

theorem segment_strict {c x y h : ℝ} (hc : Feasible c) (hx : 0 < x) (hxy : x < y)
    (hh : 0 < h) (hend : x + h ≤ y + c*h) : phi x y < phi (x+h) (y+c*h) := by
  let g := fun t => phi (x+t) (y+c*t)
  have sep (t : ℝ) (ht : t ∈ Ioo 0 h) : x + t < y + c*t := by
    rcases le_or_gt 1 c with hc₁ | hc₁
    · linarith only [hxy, mul_le_mul_of_nonneg_right hc₁ ht.1.le]
    · linarith only [hend, mul_lt_mul_of_pos_right hc₁ (sub_pos.mpr ht.2)]
  have cont : ContinuousOn g (Icc 0 h) := by
    intro t ht
    have ht' := add_pos_of_pos_of_nonneg hx ht.1
    have hy : x + t ≤ y + c*t := by
      rcases ht.2.eq_or_lt with rfl | ht₂
      · exact hend
      rcases ht.1.eq_or_lt with h₀ | ht₁
      · simpa [← h₀] using hxy.le
      exact (sep t ⟨ht₁, ht₂⟩).le
    exact (line_deriv ht' (ht'.trans_le hy)).continuousAt.continuousWithinAt
  have d (t : ℝ) (ht : t ∈ interior (Icc 0 h)) :
      0 < x + t ∧ x + t < y + c*t := by
    rw [interior_Icc] at ht
    exact ⟨add_pos hx ht.1, sep t ht⟩
  have h₀ : 0 ∈ Icc 0 h := ⟨le_rfl, hh.le⟩
  have h₁ : h ∈ Icc 0 h := ⟨hh.le, le_rfl⟩
  suffices g 0 < g h by simpa [g] using this
  rcases le_or_gt c 0 with hc' | hc'
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _) cont ?_ h₀ h₁ hh
    intro t ht
    obtain ⟨a, b⟩ := d t ht
    have e := a.trans b
    unfold g
    rw [(line_deriv a e).deriv]
    exact div_pos (direction_pos hc hc' a b) (pow_pos (add_pos (F_pos a) (F_pos e)) _)
  have mono : MonotoneOn g (Icc 0 h) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) cont ?_ ?_
    · intro t ht
      obtain ⟨a, b⟩ := d t ht
      exact (line_deriv a (a.trans b)).differentiableAt.differentiableWithinAt
    intro t ht
    obtain ⟨a, b⟩ := d t ht
    unfold g
    rw [(line_deriv a (a.trans b)).deriv]
    exact div_nonneg (hc _ _ a b) (sq_nonneg _)
  by_contra! hle
  apply line_not_constant hc' hx (hx.trans hxy) hh (k := g 0)
  exact fun t ht => le_antisymm ((mono ht h₁ ht.2).trans hle) (mono h₀ ht ht.1)

#print axioms segment_strict
end CriticalDirection
