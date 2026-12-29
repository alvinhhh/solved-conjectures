import YangBase

open Set Filter Topology
noncomputable section
namespace YangSharp

def critical (p x : ℝ) : ℝ :=
  Real.arsinh ((x - 1) / (x + 1)) -
    Real.sqrt 2 * (x - 1) / ((x + 1) * Real.sqrt (x ^ 2 + 1)) *
      ((x ^ p + 1) / (x ^ (p - 1) + 1))

private theorem power_deriv_pos_arg {p x : ℝ} (hp : 1 < p) (hx : 0 < x) :
    HasDerivAt (power p) (power p x * (x ^ (p - 1) / (1 + x ^ p))) x := by
  have hp0 : 0 < p := by linarith
  have hu : 0 < (1 + x ^ p) / 2 := by positivity
  have h := Real.hasDerivAt_rpow_const (x := x) (p := p) (Or.inl hx.ne')
  have hd := ((h.const_add 1).div_const 2).rpow_const (p := 1 / p) (Or.inl hu.ne')
  unfold power
  convert hd using 1
  rw [Real.rpow_sub_one hu.ne']
  field_simp

private theorem arsinh_deriv_ratio {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => Real.arsinh ((1 - y) / (1 + y)))
      (-(Real.sqrt 2 / ((x + 1) * Real.sqrt (x ^ 2 + 1)))) x := by
  have h1 : 0 < 1 + x := by positivity
  have hs : 1 + ((1 - x) / (1 + x)) ^ 2 = 2 * (x ^ 2 + 1) / (1 + x) ^ 2 := by
    field_simp
    ring
  have h := ((hasDerivAt_id' x).const_sub 1).fun_div
    ((hasDerivAt_id' x).const_add 1) h1.ne'
  convert h.arsinh using 1
  rw [smul_eq_mul, hs, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
    Real.sqrt_sq h1.le, add_comm x 1]
  field_simp
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem critical_of_localMax {p x : ℝ} (hp : 1 < p) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hm : IsLocalMax (fun y => ns y / power p y) x) : critical p x = 0 := by
  obtain ⟨hx0, hx1⟩ := hx
  let A := Real.arsinh ((1 - x) / (1 + x))
  let D := Real.sqrt 2 / ((x + 1) * Real.sqrt (x ^ 2 + 1))
  have ha : 0 < A := Real.arsinh_pos_iff.mpr (div_pos (sub_pos.mpr hx1) (by positivity))
  have hP : 0 < power p x := by unfold power; positivity
  have hn : HasDerivAt ns (((1 - x) * D - A) / (2 * A ^ 2)) x := by
    have hd := ((hasDerivAt_id' x).const_sub 1).fun_div
      ((arsinh_deriv_ratio hx0).const_mul 2) (mul_pos two_pos ha).ne'
    unfold ns
    convert hd using 1
    change _ = (-1 * (2 * A) - (1 - x) * (2 * -D)) / (2 * A) ^ 2
    field_simp
    ring
  have hz := hm.hasDerivAt_eq_zero (hn.fun_div (power_deriv_pos_arg hp hx0) hP.ne')
  rw [div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hP.ne'), sub_eq_zero,
    mul_left_comm (ns x) (power p x), mul_comm (power p x), mul_left_inj' hP.ne'] at hz
  have hnval : ns x = (1 - x) / (2 * A) := rfl
  rw [hnval] at hz
  field_simp at hz
  have hxpow : x ^ p = x ^ (p - 1) * x := by
    rw [Real.rpow_sub_one hx0.ne', div_mul_cancel₀ _ hx0.ne']
  have he : A = D * (1 - x) * ((x ^ p + 1) / (x ^ (p - 1) + 1)) := by
    rw [← mul_div_assoc, eq_div_iff (by positivity)]
    rw [hxpow] at hz ⊢
    linarith only [hz]
  unfold critical
  rw [show (x - 1) / (x + 1) = -((1 - x) / (1 + x)) by
        rw [← neg_div, neg_sub, add_comm x 1], Real.arsinh_neg]
  change -A - _ = 0
  rw [he]
  unfold D
  ring

end YangSharp
