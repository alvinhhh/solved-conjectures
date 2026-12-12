import IVDual

namespace Inverse

variable {q : ℝ → ℝ}

private theorem split_deriv {a b : ℝ → ℝ} (ha : Event a) (hb : Event b) :
    deriv (fun t => (1-t) * a t + t * b t) =
      fun t => (1-t) * deriv a t + t * deriv b t + (b t - a t) := by
  funext t
  have d : HasDerivAt (fun u => (1-u) * a u + u * b u)
      ((0-1)*a t + (1-t)*deriv a t + (1*b t + t*deriv b t)) t :=
    (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)).mul
      (ha.differentiable t).hasDerivAt).add
      ((hasDerivAt_id' t).mul (hb.differentiable t).hasDerivAt)
  rw [d.deriv]
  ring

private theorem cont_deriv_const (c : ℝ) : Continuous (deriv (fun _ : ℝ => c)) := by
  rw [show deriv (fun _ : ℝ => c) = fun _ => 0 by funext t; simp]
  exact continuous_const

theorem Event.cont_deriv (h : Event q) : Continuous (deriv q) := by
  induction h with
  | zero => exact cont_deriv_const 0
  | one => exact cont_deriv_const 1
  | split ha hb _ ia ib =>
    rw [split_deriv ha hb]
    exact (((continuous_const.sub continuous_id).mul ia).add (continuous_id.mul ib)).add
      (hb.differentiable.continuous.sub ha.differentiable.continuous)

theorem Event.deriv_nonneg (h : Event q) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ deriv q t := by
  induction h with
  | zero => simp
  | one => simp
  | split ha hb hab ia ib =>
    rw [split_deriv ha hb]
    exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ia)
      (mul_nonneg ht.1 ib)) (sub_nonneg.mpr (hab t ht))

theorem Event.monotoneOn (h : Event q) : MonotoneOn q (Set.Icc 0 1) :=
  monotoneOn_of_deriv_nonneg (convex_Icc _ _) h.differentiable.continuous.continuousOn
    h.differentiable.differentiableOn (fun _ ht => h.deriv_nonneg (interior_subset ht))

theorem Event.variance (h : Event q) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    q t * (1-q t) ≤ t*(1-t)*deriv q t := by
  induction h with
  | zero => simp
  | one => simp
  | @split a b ha hb hab ia ib =>
    have hs := sub_nonneg.mpr ht.2
    have hgap : b t - a t ≤ 1 :=
      (sub_le_self _ (ha.range01 ht).1).trans (hb.range01 ht).2
    have hsq : (b t - a t)^2 ≤ b t - a t := by
      rw [sq]
      exact mul_le_of_le_one_right (sub_nonneg.mpr (hab t ht)) hgap
    rw [split_deriv ha hb]
    calc
      _ = (1-t) * (a t * (1-a t)) + t * (b t * (1-b t)) +
          t*(1-t)*(b t - a t)^2 := by ring
      _ ≤ (1-t) * (t*(1-t)*deriv a t) + t * (t*(1-t)*deriv b t) +
          t*(1-t)*(b t - a t) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left ia hs)
          (mul_le_mul_of_nonneg_left ib ht.1))
          (mul_le_mul_of_nonneg_left hsq (mul_nonneg ht.1 hs))
      _ = _ := by ring

end Inverse

#print axioms Inverse.Event.cont_deriv
#print axioms Inverse.Event.deriv_nonneg
#print axioms Inverse.Event.monotoneOn
#print axioms Inverse.Event.variance
