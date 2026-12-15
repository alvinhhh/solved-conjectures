import DirectionModel
import RateDerivative
import Mathlib.Analysis.Calculus.Deriv.Slope

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SeriesAllocation
open Set Filter Topology CriticalDirection

def density (a b : ℝ) := deriv (ParallelRates.block a b 1)

theorem density_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    0 < density a b t :=
  ParallelRates.density_pos 1 ha hb ht

private theorem score_phi {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    t * ParallelRates.score a b 1 t = -phi (a*t) (b*t) := by
  have hr := (ParallelRates.rate_pos 1 ha hb ht).ne'
  have hF := (add_pos (F_pos (mul_pos ha ht)) (F_pos (mul_pos hb ht))).ne'
  rw [phi, ← neg_div, eq_div_iff hF, ParallelRates.score]
  field_simp [hr]
  have ha' := (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha ht))).ne'
  have hb' := (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hb ht))).ne'
  simp only [ParallelRates.rate, ParallelRates.ratePrime, Nat.cast_one, one_mul, F]
  generalize hx : Real.exp (a*t) - 1 = x at ha' ⊢
  generalize hy : Real.exp (b*t) - 1 = y at hb' ⊢
  field_simp [ha', hb']
  rw [← hx, ← hy]
  ring_nf

private theorem density_deriv {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    HasDerivAt (density a b) (density a b t * (-phi (a*t) (b*t) / t)) t := by
  rw [← score_phi ha hb ht, mul_div_cancel_left₀ _ ht.ne']
  exact ParallelRates.density_deriv 1 ha hb ht

theorem ratio_deriv {a b u v t : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u)
    (hv : 0 < v) (ht : 0 < t) :
    HasDerivAt (fun z => density a b z / density u v z)
      ((density a b t / density u v t / t) * (phi (u*t) (v*t) - phi (a*t) (b*t))) t := by
  have hd := (density_pos hu hv ht).ne'
  refine ((density_deriv ha hb ht).div (density_deriv hu hv ht) hd).congr_deriv ?_
  field_simp [hd]
  ring_nf


theorem score_iff {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v) :
    MonotoneOn (fun z => density a b z / density u v z) (Ioi 0) ↔
    ∀ t : ℝ, 0 < t → phi (a*t) (b*t) ≤ phi (u*t) (v*t) := by
  constructor
  · intro hm t ht
    have hd := hm.derivWithin_nonneg (x := t)
    rw [derivWithin_of_isOpen isOpen_Ioi ht, (ratio_deriv ha hb hu hv ht).deriv] at hd
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hd
      (div_pos (div_pos (density_pos ha hb ht) (density_pos hu hv ht)) ht))
  · intro h
    refine monotoneOn_of_deriv_nonneg (convex_Ioi _)
      (fun t ht => (ratio_deriv ha hb hu hv ht).continuousAt.continuousWithinAt)
      (fun t ht => (ratio_deriv ha hb hu hv (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' : 0 < t := interior_subset ht
    rw [(ratio_deriv ha hb hu hv ht').deriv]
    exact mul_nonneg (div_pos (div_pos (density_pos ha hb ht') (density_pos hu hv ht')) ht').le
      (sub_nonneg.mpr (h t ht'))

#print axioms density
#print axioms density_pos
#print axioms ratio_deriv
#print axioms score_iff
end SeriesAllocation
