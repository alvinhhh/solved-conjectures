import DirectionScaled

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CriticalDirection
open Set

private theorem numerator_pos {x : ℝ} (hx : 0 < x) :
    0 < x * Real.exp x - (Real.exp x - 1) := by
  have h := Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')
  rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos x)] at h
  linarith

private theorem gap_numerator_pos {x : ℝ} (hx : 0 < x) :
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
    exact numerator_pos ht
  have gz : g 0 = 0 := by simp [g]
  exact gz.symm.trans_lt (mg (mem_Ici.mpr le_rfl) hx.le hx)

private theorem ratio_bounds {x : ℝ} (hx : 0 < x) :
    (1 / 2 : ℝ) ≤ Fp x / F x ∧ Fp x / F x ≤ 1 := by
  have hid : (2 * Fp x - F x) * x ^ 2 = (x - 2) * Real.exp x + x + 2 := by
    unfold F Fp
    field_simp
    ring
  have hid' : (F x - Fp x) * x ^ 2 = Real.exp x - 1 - x := by
    unfold F Fp
    field_simp
    ring
  have hg := gap_numerator_pos hx
  have he := Real.add_one_le_exp x
  have hp := sq_pos_of_pos hx
  have hl : F x ≤ 2 * Fp x := by nlinarith
  have hu : Fp x ≤ F x := by nlinarith
  constructor
  · apply (le_div_iff₀ (F_pos hx)).mpr
    nlinarith
  · apply (div_le_iff₀ (F_pos hx)).mpr
    linarith

private theorem exponential_ratio {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    Real.exp ((y-x)/2) ≤ F y / F x := by
  let g := fun t : ℝ => F t * Real.exp (-t/2)
  have dg (t : ℝ) (ht : 0 < t) :
      HasDerivAt g ((Fp t - F t / 2) * Real.exp (-t/2)) t := by
    have hd := ((hasDerivAt_id' t).neg.div_const 2).exp
    convert (F_deriv ht).mul hd using 1
    dsimp [g]
    ring
  have mg : MonotoneOn g (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi _)
      (fun t ht => (dg t ht).continuousAt.continuousWithinAt) ?_ ?_
    · intro t ht
      exact (dg t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 0 < t := interior_subset ht
      rw [(dg t ht').deriv]
      apply mul_nonneg _ (Real.exp_pos _).le
      have hr := (ratio_bounds ht').1
      have h := (le_div_iff₀ (F_pos ht')).mp hr
      linarith
  have hm := mg hx (hx.trans hxy) hxy.le
  have heq : Real.exp (-x/2) * Real.exp (y/2) = Real.exp ((y-x)/2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have heq' : Real.exp (-y/2) * Real.exp (y/2) = 1 := by
    rw [← Real.exp_add]
    convert Real.exp_zero using 1
    congr 1
    ring
  have hm' := mul_le_mul_of_nonneg_right hm (Real.exp_pos (y/2)).le
  dsimp [g] at hm'
  rw [mul_assoc, heq, mul_assoc, heq', mul_one] at hm'
  exact (le_div_iff₀ (F_pos hx)).mpr (by nlinarith)

private theorem scaled_lower {c x y : ℝ} (hc : 0 ≤ c) (hx : 0 < x) (hxy : x < y) :
    1 + F y / F x + (y-x)/2 + c * (1-(y-x)) ≤ scaled c x y := by
  have hy := hx.trans hxy
  have hs : 0 ≤ y-x := sub_nonneg.mpr hxy.le
  have hax := ratio_bounds hx
  have hay := ratio_bounds hy
  have hqx : 0 ≤ Fp x / F x := by linarith [hax.1]
  have hqy : 0 ≤ Fp y / F y := by linarith [hay.1]
  have hab : 0 ≤ F x / F y := (div_pos (F_pos hx) (F_pos hy)).le
  have h2a : 0 ≤ 2 / F x := (div_pos zero_lt_two (F_pos hx)).le
  have h2b : 0 ≤ 2 / F y := (div_pos zero_lt_two (F_pos hy)).le
  have hfirst : (y-x)/2 ≤ (Fp x / F x) * (y-x + 2/F y) := by
    nlinarith [mul_le_mul_of_nonneg_right hax.1 hs, mul_nonneg hqx h2b]
  have hsecond : 1-(y-x) ≤ 1 + F x / F y - (Fp y / F y) * (y-x - 2/F x) := by
    nlinarith [mul_le_mul_of_nonneg_right hay.2 hs, mul_nonneg hqy h2a]
  unfold scaled
  nlinarith [mul_le_mul_of_nonneg_left hsecond hc]

theorem small_gap {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hs : y-x ≤ 1) :
    0 < scaled (107/10) x y := by
  have h := scaled_lower (c := 107/10) (by norm_num) hx hxy
  have hr := div_pos (F_pos (hx.trans hxy)) (F_pos hx)
  have hp := sub_pos.mpr hxy
  nlinarith

private theorem exp_eight : (256 : ℝ) < Real.exp 8 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    norm_num at this ⊢
    exact this
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have h2 : (4 : ℝ) < Real.exp 2 := by rw [he2]; nlinarith [Real.exp_pos 1]
  have he4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by
    rw [← Real.exp_add]
    norm_num
  have h4 : (16 : ℝ) < Real.exp 4 := by rw [he4]; nlinarith [Real.exp_pos 2]
  have he8 : Real.exp 8 = Real.exp 4 * Real.exp 4 := by
    rw [← Real.exp_add]
    norm_num
  rw [he8]
  nlinarith [Real.exp_pos 4]

private theorem large_exponential {s : ℝ} (hs : 16 ≤ s) : 16*s ≤ Real.exp (s/2) := by
  have ht : 1 ≤ 1 + (s/2-8) := by linarith
  have he := Real.add_one_le_exp (s/2-8)
  have heq : Real.exp (s/2) = Real.exp 8 * Real.exp (s/2-8) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hprod := mul_le_mul_of_nonneg_left he (Real.exp_pos 8).le
  have hprod' := mul_le_mul_of_nonneg_right exp_eight.le (by linarith : 0 ≤ (s/2-8)+1)
  rw [heq]
  nlinarith

theorem large_gap {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hs : 16 ≤ y-x) :
    0 < scaled (107/10) x y := by
  have h := scaled_lower (c := 107/10) (by norm_num) hx hxy
  have hr := (large_exponential hs).trans (exponential_ratio hx hxy)
  nlinarith

theorem slope_one {x y : ℝ} (hx : 0 < x) (hxy : x < y) : 0 < scaled 1 x y := by
  have h := scaled_lower (c := 1) zero_le_one hx hxy
  have hr := (Real.add_one_le_exp ((y-x)/2)).trans (exponential_ratio hx hxy)
  nlinarith

#print axioms small_gap
#print axioms large_gap
#print axioms slope_one
end CriticalDirection
