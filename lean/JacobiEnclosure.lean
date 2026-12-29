import JacobiPhase

/-! A rational bracket for the positive scale, using the arctangent integral. -/

noncomputable section
open Set MeasureTheory

namespace JacobiCritical

private def tailInt (t : ℝ) (n : ℕ) := ∫ x in (0:ℝ)..t, x^n / (1+x^2)

private theorem tail_nonneg {t : ℝ} (ht : 0 < t) (n : ℕ) : 0 ≤ tailInt t n := by
  apply intervalIntegral.integral_nonneg ht.le
  intro x hx
  have hx' : 0 ≤ x := hx.1
  positivity

private theorem tail_step (t : ℝ) (n : ℕ) :
    tailInt t n + tailInt t (n+2) = t^(n+1)/((n:ℝ)+1) := by
  have hi (k : ℕ) : IntervalIntegrable (fun x : ℝ => x^k / (1+x^2)) volume 0 t :=
    (continuous_id.pow k).div (by fun_prop) (fun x => by positivity) |>.intervalIntegrable _ _
  have eq : (∫ x in (0:ℝ)..t, x^n) = t^(n+1)/((n:ℝ)+1) := by
    rw [integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  rw [← eq, tailInt, tailInt, ← intervalIntegral.integral_add (hi n) (hi (n+2))]
  apply intervalIntegral.integral_congr
  intro x _
  change x^n / (1+x^2) + x^(n+2) / (1+x^2) = x^n
  rw [← add_div, pow_add]
  have h : 0 < 1 + x^2 := by positivity
  field_simp

private def upperSum (t : ℝ) :=
  t-t^3/3+t^5/5-t^7/7+t^9/9-t^11/11+t^13/13

private theorem atan_bounds {t : ℝ} (ht : 0 < t) :
    upperSum t - t^15/15 ≤ Real.arctan t ∧ Real.arctan t ≤ upperSum t := by
  have h₀ : tailInt t 0 = Real.arctan t := by
    simp only [tailInt, pow_zero, integral_one_div_one_add_sq, Real.arctan_zero, sub_zero]
  have h1 := tail_step t 0
  have h3 := tail_step t 2
  have h5 := tail_step t 4
  have h7 := tail_step t 6
  have h9 := tail_step t 8
  have h11 := tail_step t 10
  have h13 := tail_step t 12
  have h15 := tail_step t 14
  norm_num at h1 h3 h5 h7 h9 h11 h13 h15
  unfold upperSum
  constructor <;> linarith only [h₀,h1,h3,h5,h7,h9,h11,h13,h15,tail_nonneg ht 14,tail_nonneg ht 16]

private def value (t p a : ℝ) :=
  2/7 - 2*(t^2+63/44)/5 + 2*(t^4+63/44*t^2+35/66)/3 -
    (t^6+63/44*t^4+35/66*t^2+5/132)*(2-t*(p-2*a))

private theorem exact_value {t : ℝ} (ht : 0 < t) :
    J7 (t^2) + boundary * J5 (t^2) = value t Real.pi (Real.arctan t) := by
  have hb := sq_pos_of_pos ht
  have h₀ := mass_formula ht
  rw [one_div, Real.arctan_inv_of_pos ht] at h₀
  have h₂ : moment (t^2) 2 = 2-t*(Real.pi-2*Real.arctan t) := by
    have e := moment_step hb 0
    norm_num at e
    rw [h₀] at e
    field_simp at e
    linarith
  have h₄ := moment_step hb 2
  have h₆ := moment_step hb 4
  have h₈ := moment_step hb 6
  norm_num at h₄ h₆ h₈
  unfold J7 J5 boundary value
  linear_combination h₈ - (t^2+63/44)*h₆ + (t^4+63/44*t^2+35/66)*h₄ -
    (t^6+63/44*t^4+35/66*t^2+5/132)*h₂

private theorem value_le {t p q a b : ℝ} (ht : 0 < t) (hp : p ≤ q) (ha : b ≤ a) :
    value t p a ≤ value t q b := by
  have h : 2 - t*(q-2*b) ≤ 2 - t*(p-2*a) := by
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) ht.le) _
  unfold value
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left h (by positivity)) _

private theorem lower_sign :
    boundary < mix ((159036544329/1000000000000)^2) := by
  let t : ℝ := 159036544329/1000000000000
  have ht : 0 < t := by norm_num [t]
  have hn : value t 3.14159265358979323847 (upperSum t - t^15/15) < 0 := by
    norm_num [value,upperSum,t]
  have hx := (value_le ht Real.pi_lt_d20.le (atan_bounds ht).1).trans_lt hn
  rw [← exact_value ht] at hx
  change boundary < mix (t^2)
  apply lt_of_mul_lt_mul_right _ (J5_pos (sq_pos_of_pos ht)).le
  linarith only [hx, mix_eq (sq_pos_of_pos ht)]

private theorem upper_sign :
    mix ((159036544330/1000000000000)^2) < boundary := by
  let t : ℝ := 159036544330/1000000000000
  have ht : 0 < t := by norm_num [t]
  have hn : 0 < value t 3.14159265358979323846 (upperSum t) := by
    norm_num [value,upperSum,t]
  have hx := hn.trans_le (value_le ht Real.pi_gt_d20.le (atan_bounds ht).2)
  rw [← exact_value ht] at hx
  change mix (t^2) < boundary
  apply lt_of_mul_lt_mul_right _ (J5_pos (sq_pos_of_pos ht)).le
  linarith only [hx, mix_eq (sq_pos_of_pos ht)]

theorem scale_bracket {B : ℝ} (hb : 0 < B) (he : mix B = boundary) :
    159036544329/1000000000000 < Real.sqrt B ∧
    Real.sqrt B < 159036544330/1000000000000 := by
  constructor
  · apply (Real.lt_sqrt (x := (159036544329/1000000000000 : ℝ)) (by norm_num)).2
    by_contra! e
    have h := mix_strict.antitoneOn hb (by norm_num) e
    rw [he] at h
    exact (not_lt_of_ge h) lower_sign
  · apply (Real.sqrt_lt hb.le (by norm_num)).2
    by_contra! e
    have h := mix_strict.antitoneOn (by norm_num) hb e
    rw [he] at h
    exact (not_lt_of_ge h) upper_sign

#print axioms scale_bracket

end JacobiCritical
