import DirectionModel

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CriticalDirection
open Set Filter Topology

private theorem fp_num_pos {x : ℝ} (hx : 0 < x) :
    0 < x * Real.exp x - (Real.exp x - 1) := by
  have h := Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')
  rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos x)] at h
  linarith

private theorem fp_pos {x : ℝ} (hx : 0 < x) : 0 < Fp x :=
  div_pos (fp_num_pos hx) (pow_pos hx 2)

theorem first_pos {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : 0 < first x y := by
  have hy := F_pos (hx.trans_le hxy)
  exact add_pos (add_pos_of_nonneg_of_pos
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hxy) (fp_pos hx).le) hy.le)
    (mul_pos (add_pos (F_pos hx) hy) hy)) (mul_pos zero_lt_two (fp_pos hx))

private theorem f_gt_one {x : ℝ} (hx : 0 < x) : 1 < F x := by
  apply (lt_div_iff₀ hx).mpr
  linarith [Real.add_one_lt_exp hx.ne']

private theorem f_increasing : StrictMonoOn F (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun _ hx => (F_deriv hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  have h : 0 < x := interior_subset hx
  rw [(F_deriv h).deriv]
  exact fp_pos h

private theorem gap_num_pos {x : ℝ} (hx : 0 < x) :
    0 < (x - 2) * Real.exp x + x + 2 := by
  let g := fun t : ℝ => (t - 2) * Real.exp t + t + 2
  have dg (t : ℝ) : HasDerivAt g (t * Real.exp t - (Real.exp t - 1)) t := by
    have h := hasDerivAt_id' t
    refine ((((h.sub_const 2).mul (Real.hasDerivAt_exp t)).add h).add_const 2).congr_deriv ?_
    ring
  have mg : StrictMonoOn g (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun t _ => (dg t).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(dg t).deriv]
    exact fp_num_pos ht
  have gz : g 0 = 0 := by simp [g]
  exact gz.symm.trans_lt (mg (mem_Ici.mpr le_rfl) hx.le hx)

private theorem gap_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => (Real.exp x - 1 - x) / (x * x))
      (((t - 2) * Real.exp t + t + 2) / t ^ 3) t := by
  have h := hasDerivAt_id' t
  refine ((((Real.hasDerivAt_exp t).sub_const 1).sub h).div (h.mul h)
    (mul_pos ht ht).ne').congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply]
  field_simp
  ring

private theorem gap_increasing : StrictMonoOn (fun x => F x - Fp x) (Ioi 0) := by
  let g := fun x : ℝ => (Real.exp x - 1 - x) / (x * x)
  have mg : StrictMonoOn g (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi _)
      (fun _ hx => (gap_deriv hx).continuousAt.continuousWithinAt) ?_
    intro x hx
    have h : 0 < x := interior_subset hx
    rw [(gap_deriv h).deriv]
    exact div_pos (gap_num_pos h) (pow_pos h 3)
  have eq (x : ℝ) (hx : 0 < x) : F x - Fp x = g x := by
    unfold F Fp g
    field_simp
    ring
  intro x hx y hy hxy
  change F x - Fp x < F y - Fp y
  rw [eq x hx, eq y hy]
  exact mg hx hy hxy

theorem minus_one {x y : ℝ} (hx : 0 < x) (hxy : x < y) : 0 < L (-1) x y := by
  have hy := hx.trans hxy
  have a := mul_pos (sub_pos.mpr hxy) (add_pos (mul_pos (fp_pos hx) (F_pos hy))
    (mul_pos (fp_pos hy) (F_pos hx)))
  have b := mul_pos (show 0 < F x + F y - 2 by linarith [f_gt_one hx, f_gt_one hy])
    (sub_pos.mpr (f_increasing hx hy hxy))
  have d : F x - Fp x < F y - Fp y := gap_increasing hx hy hxy
  unfold L first
  linarith only [a, b, d]

theorem feasible_lower {c : ℝ} (hc : Feasible c) : -1 ≤ c := by
  have h : ContinuousAt (L c 1) 1 := by
    unfold L first F Fp
    fun_prop (disch := norm_num)
  have hlim : 0 ≤ L c 1 1 := by
    apply ge_of_tendsto (h.continuousWithinAt (s := Ioi 1))
    exact eventually_mem_nhdsWithin.mono fun y hy => hc 1 y zero_lt_one hy
  apply le_of_mul_le_mul_right _ (first_pos (x := 1) zero_lt_one le_rfl)
  unfold L at hlim
  linarith

#print axioms first_pos
#print axioms minus_one
#print axioms feasible_lower
end CriticalDirection
