import DirectionModel
import RateProduct
import RateDerivative

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CriticalDirection
open Filter
open scoped Topology

def density (a b : ℝ) : ℝ → ℝ := deriv (ParallelRates.productCDF ![a, b])

private theorem density_eq {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    density a b =ᶠ[𝓝 t] deriv (ParallelRates.block a b 1) := by
  have hr : ∀ i : Fin 2, 0 < ![a, b] i := Fin.forall_fin_two.mpr ⟨ha, hb⟩
  have he : ParallelRates.productCDF ![a, b] =ᶠ[𝓝 t] ParallelRates.block a b 1 := by
    filter_upwards [eventually_gt_nhds ht] with x hx
    rw [ParallelRates.product_cdf _ hr hx, ParallelRates.maximumCDF, Fin.prod_univ_two,
      ParallelRates.block, pow_one]
    rfl
  exact he.deriv

theorem density_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    0 < density a b t := by
  rw [(density_eq ha hb ht).eq_of_nhds]
  exact ParallelRates.density_pos 1 ha hb ht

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
  have he := density_eq ha hb ht
  rw [he.eq_of_nhds, ← score_phi ha hb ht, mul_div_cancel_left₀ _ ht.ne']
  exact (ParallelRates.density_deriv 1 ha hb ht).congr_of_eventuallyEq he

theorem ratio_deriv {a b u v t : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u)
    (hv : 0 < v) (ht : 0 < t) :
    HasDerivAt (fun z => density a b z / density u v z)
      ((density a b t / density u v t / t) * (phi (u*t) (v*t) - phi (a*t) (b*t))) t := by
  have hd := (density_pos hu hv ht).ne'
  refine ((density_deriv ha hb ht).div (density_deriv hu hv ht) hd).congr_deriv ?_
  field_simp [hd]
  ring

#print axioms density
#print axioms density_pos
#print axioms ratio_deriv

end CriticalDirection
