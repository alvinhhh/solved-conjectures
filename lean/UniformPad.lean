import RateAnswer

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace UniformRaise

open ParallelRates Filter Topology

private theorem newFactor (z t : ℝ) :
    HasDerivAt (fun x : ℝ => 1 - Real.exp (-(z * x))) (z * Real.exp (-(z * t))) t := by
  refine ((((hasDerivAt_id' t).const_mul z).neg.exp).const_sub 1).congr_deriv ?_
  simp [mul_comm]

private theorem density_pad_eq {m : ℕ} (r : Fin (m+1) → ℝ) (hr : ∀ i, 0 < r i)
    {z t : ℝ} (hz : 0 < z) (ht : 0 < t) :
    density (Fin.snoc (α := fun _ => ℝ) r z) t =
      density r t * (1 - Real.exp (-(z * t))) + productCDF r t * (z * Real.exp (-(z * t))) := by
  have hp : ∀ i, 0 < Fin.snoc (α := fun _ => ℝ) r z i := by
    intro i
    cases i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using hz
    | cast j => simpa only [Fin.snoc_castSucc] using hr j
  have hd : DifferentiableAt ℝ (maximumCDF r) t := by
    exact DifferentiableAt.fun_finsetProd (u := Finset.univ)
      (f := fun i x => 1 - Real.exp (-(r i * x)))
      (fun i _ => (newFactor (r i) t).differentiableAt)
  have h : DifferentiableAt ℝ (productCDF r) t := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds ht] with x hx
    exact product_cdf r hr hx
  have he : productCDF (Fin.snoc (α := fun _ => ℝ) r z) =ᶠ[𝓝 t]
      productCDF r * (fun x : ℝ => 1 - Real.exp (-(z * x))) := by
    filter_upwards [eventually_gt_nhds ht] with x hx
    rw [Pi.mul_apply, product_cdf _ hp hx, product_cdf _ hr hx, maximumCDF,
      Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, maximumCDF]
  exact ((h.hasDerivAt.mul (newFactor z t)).congr_of_eventuallyEq he).deriv

theorem density_pad {m : ℕ} (r : Fin (m+1) → ℝ) (hr : ∀ i, 0 < r i)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun z : ℝ => density (Fin.snoc (α := fun _ => ℝ) r z) t)
      atTop (𝓝 (density r t)) := by
  have hm : Tendsto (fun z : ℝ => z * t) atTop atTop := tendsto_id.atTop_mul_const ht
  have he : Tendsto (fun z : ℝ => Real.exp (-(z * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hm
  have hz : Tendsto (fun z : ℝ => z * Real.exp (-(z * t))) atTop (𝓝 0) := by
    have hh := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hm).div_const t
    rw [zero_div] at hh
    refine hh.congr fun z => ?_
    rw [Function.comp_apply, pow_one, mul_right_comm z t, mul_div_cancel_right₀ _ ht.ne']
  have hl := ((he.const_sub 1).const_mul (density r t)).add (hz.const_mul (productCDF r t))
  rw [sub_zero, mul_one, mul_zero, add_zero] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z h
  exact (density_pad_eq r hr h ht).symm

theorem density_pad_pos {m : ℕ} (r : Fin (m+1) → ℝ) (hr : ∀ i, 0 < r i)
    (hd : ∀ t : ℝ, 0 < t → 0 < density r t) {z t : ℝ} (hz : 0 < z) (ht : 0 < t) :
    0 < density (Fin.snoc (α := fun _ => ℝ) r z) t := by
  rw [density_pad_eq r hr hz ht]
  have hpos : ∀ a : ℝ, 0 < a → 0 < 1 - Real.exp (-(a * t)) :=
    fun _ ha => sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ha ht)))
  have hp : 0 < productCDF r t := by
    rw [product_cdf r hr ht, maximumCDF]
    exact Finset.prod_pos (fun i _ => hpos _ (hr i))
  exact add_pos (mul_pos (hd t ht) (hpos _ hz)) (mul_pos hp (mul_pos hz (Real.exp_pos _)))

#print axioms density_pad
#print axioms density_pad_pos

end UniformRaise
