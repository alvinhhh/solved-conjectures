import YangBase

open Set Filter Topology
noncomputable section
namespace YangSharp

private theorem YL_ns_deriv : ∃ d : ℝ, 0 < d ∧ HasDerivAt ns d 0 := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have ha : 0 < Real.arsinh 1 := by
    by_contra! h
    have := Real.sinh_le_sinh.mpr h
    norm_num at this
  have hb : Real.arsinh 1 < Real.sqrt 2 := by
    have h := Real.log_lt_sub_one_of_pos (show 0 < 1 + Real.sqrt 2 by positivity)
      (by linarith)
    norm_num [Real.arsinh]
    linarith
  have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_sub 1
  have h2 : HasDerivAt (fun x : ℝ => 1 + x) 1 0 :=
    (hasDerivAt_id' (0 : ℝ)).const_add 1
  have ht : HasDerivAt (fun x : ℝ => (1 - x) / (1 + x)) (-2) 0 := by
    have h := h1.div h2 (by norm_num)
    norm_num at h
    exact h
  have hr : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by
    rw [inv_mul_eq_div, div_eq_iff hs.ne']
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hd : HasDerivAt (fun x : ℝ => 2 * Real.arsinh ((1 - x) / (1 + x)))
      (2 * (-Real.sqrt 2)) 0 := by
    apply HasDerivAt.const_mul
    have h := ht.arsinh
    norm_num [smul_eq_mul] at h
    simpa [hr] using h
  refine ⟨_, ?_, h1.div hd (by simp [ha.ne'])⟩
  apply div_pos
  · simp only [sub_zero, add_zero, div_one]
    linarith
  · simp only [sub_zero, add_zero, div_one]
    positivity

private theorem YL_power_deriv {q : ℝ} (hq : 1 < q) : HasDerivAt (power q) 0 0 := by
  have hq0 : q ≠ 0 := by linarith
  have h := Real.hasDerivAt_rpow_const (x := (0 : ℝ)) (Or.inr hq.le)
  have hp := ((h.const_add 1).div_const 2).rpow_const (p := 1 / q)
    (Or.inl (by simp [Real.zero_rpow hq0]))
  unfold power
  simpa [Real.zero_rpow (sub_pos.mpr hq).ne'] using hp

theorem above_zero {q : ℝ} (hq : 1 < q) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ns 0 / power q 0 < ns x / power q x := by
  have hp : 0 < power q 0 := by
    rw [power, Real.zero_rpow (show q ≠ 0 by linarith)]
    positivity
  obtain ⟨d, hd, hn⟩ := YL_ns_deriv
  have h := hn.div (YL_power_deriv hq) hp.ne'
  have hpos : 0 < (d * power q 0 - ns 0 * 0) / power q 0 ^ 2 := by
    rw [mul_zero, sub_zero]
    positivity
  have he := h.tendsto_slope_zero_right.eventually (lt_mem_nhds hpos)
  have hi : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨x, hx, hx'⟩ := (hi.and he).exists
  refine ⟨x, hx, sub_pos.mp ?_⟩
  simp only [smul_eq_mul, zero_add, Pi.div_apply] at hx'
  exact pos_of_mul_pos_right hx' (inv_nonneg.mpr hx.1.le)

end YangSharp
