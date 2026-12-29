import YangBase

open Set Filter Topology
noncomputable section
namespace YangSharp

def rise (r x : ℝ) : ℝ := ((1 - x ^ r) / (1 + x ^ r)) / ((1 - x) / (1 + x))

private theorem sinh_scale_lt {r t : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) :
    Real.sinh (r * t) < r * Real.sinh t := by
  have hm : StrictMonoOn (fun u => r * Real.sinh u - Real.sinh (r * u)) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) (by fun_prop) ?_
    intro u hu
    rw [interior_Ici, mem_Ioi] at hu
    have hc := Real.cosh_strictMonoOn (mem_Ici.mpr (mul_pos hr.1 hu).le)
      (mem_Ici.mpr hu.le) (mul_lt_of_lt_one_left hu hr.2)
    rw [(((Real.hasDerivAt_sinh u).const_mul r).fun_sub (hasDerivAt_const_mul r (x := u)).sinh).deriv]
    rw [sub_pos, mul_comm (Real.cosh _)]
    exact mul_lt_mul_of_pos_left hc hr.1
  have h := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht
  simpa only [mul_zero, Real.sinh_zero, sub_zero, sub_pos] using h

private theorem rise_deriv_neg {r x : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) : deriv (rise r) x < 0 := by
  have hcontactRatio := hx.1
  have hp := Real.rpow_pos_of_pos hcontactRatio r
  have hd : 0 < (1 - x) / (1 + x) := div_pos (sub_pos.mpr hx.2) (by positivity)
  have h := sinh_scale_lt hr (neg_pos.mpr (Real.log_neg hcontactRatio hx.2))
  rw [mul_neg, ← Real.log_rpow hcontactRatio, Real.sinh_neg, Real.sinh_neg,
    Real.sinh_log hp, Real.sinh_log hcontactRatio] at h
  have dp := Real.hasDerivAt_rpow_const (p := r) (Or.inl hcontactRatio.ne')
  have dx := hasDerivAt_id' x
  have dn := (dp.const_sub 1).fun_div (dp.const_add 1) (show 1 + x ^ r ≠ 0 by positivity)
  have dd := (dx.const_sub 1).fun_div (dx.const_add 1) (show 1 + x ≠ 0 by positivity)
  unfold rise
  rw [(dn.fun_div dd hd.ne').deriv]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hd)
  rw [Real.rpow_sub_one hcontactRatio.ne']
  field_simp at h ⊢
  linarith only [h]

theorem rise_anti {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    StrictAntiOn (rise r) (Ioo (0 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) ?_ ?_
  · intro x hx
    exact (differentiableAt_of_deriv_ne_zero (rise_deriv_neg hr hx).ne).continuousAt.continuousWithinAt
  · exact fun _ hx => rise_deriv_neg hr (interior_subset hx)

end YangSharp
