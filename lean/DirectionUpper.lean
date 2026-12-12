import DirectionModel
import DirectionExp

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace CriticalDirection

def testX : ℝ := 6329766277200386302418286227294 / 10^30
def testY : ℝ := 9095166727874532441121927850129 / 10^30

private def fpAt (x a : ℝ) : ℝ := ((x-1)*a+1) / x^2

private theorem enclosing {c x y l u v w : ℝ}
    (hc : 0 ≤ c) (hx : 1 < x) (hy : x < y)
    (_hu : 1 < l) (hv : 1 < v)
    (hxl : l ≤ Real.exp x) (hxu : Real.exp x ≤ u)
    (hyl : v ≤ Real.exp y) (hyu : Real.exp y ≤ w)
    (hs : 2 ≤ (y-x)*((l-1)/x)) :
    L c x y ≤
      ((w-1)/y + c*((u-1)/x)) * ((u-1)/x + (w-1)/y) +
      fpAt x u * ((y-x)*((w-1)/y)+2) -
      c * fpAt y v * ((y-x)*((l-1)/x)-2) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := hx0.trans hy
  have hs0 := sub_pos.mpr hy
  have a := F_pos hx0
  have b := F_pos hy0
  have h₁ : F x ≤ (u-1)/x := div_le_div_of_nonneg_right (sub_le_sub_right hxu _) hx0.le
  have h₂ : F y ≤ (w-1)/y := div_le_div_of_nonneg_right (sub_le_sub_right hyu _) hy0.le
  have h₃ : (l-1)/x ≤ F x := div_le_div_of_nonneg_right (sub_le_sub_right hxl _) hx0.le
  have h₄ : Fp x ≤ fpAt x u := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg x)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr hxu)]
  have h₅ : fpAt y v ≤ Fp y := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg y)
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hx.trans hy).le) (sub_nonneg.mpr hyl)]
  have ht : 0 < fpAt y v := by
    unfold fpAt
    have : 0 < y-1 := by linarith
    have : 0 < v := by linarith
    positivity
  have hw : 0 < fpAt x u := by
    unfold fpAt
    have : 0 < x-1 := by linarith
    have : 0 < u := by linarith
    positivity
  rw [show L c x y = (F y+c*F x)*(F x+F y)+Fp x*((y-x)*F y+2) -
      c*Fp y*((y-x)*F x-2) by unfold L first; ring]
  refine sub_le_sub (add_le_add ?_ ?_) ?_
  · exact mul_le_mul (add_le_add h₂ (mul_le_mul_of_nonneg_left h₁ hc))
      (add_le_add h₁ h₂) (add_pos a b).le
      (add_nonneg (b.le.trans h₂) (mul_nonneg hc (a.le.trans h₁)))
  · exact mul_le_mul h₄ (add_le_add (mul_le_mul_of_nonneg_left h₂ hs0.le) le_rfl)
      (by positivity) hw.le
  · exact mul_le_mul (mul_le_mul_of_nonneg_left h₅ hc)
      (sub_le_sub (mul_le_mul_of_nonneg_left h₃ hs0.le) le_rfl)
      (sub_nonneg.mpr hs) (mul_nonneg hc (ht.le.trans h₅))

theorem negative_point : L rightBound testX testY < 0 := by
  unfold testX testY rightBound
  apply lt_of_le_of_lt (enclosing _ _ _ _ _ exp_x_bounds.1 exp_x_bounds.2
    exp_y_bounds.1 exp_y_bounds.2 _)
  all_goals norm_num [fpAt]

theorem upper_fails : ¬ Feasible rightBound := by
  intro hp
  exact negative_point.not_ge (hp testX testY (by norm_num [testX]) (by norm_num [testX,testY]))

#print axioms negative_point
#print axioms upper_fails
end CriticalDirection
