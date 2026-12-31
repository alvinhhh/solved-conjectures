import ApprovalCore

namespace ApprovalBound

noncomputable section

/-- A rational antiderivative bound, used only between 1 and 8/3. -/
def arc (x : ℝ) : ℝ :=
  1 - 1/x + (9/64)*(x-1) - (9/4)*(x^2-1)/(x^2 + 4*x + 1)

def zeta (x : ℝ) : ℝ := 1 / max x 1

def rate (x : ℝ) : ℝ := max (zeta x - 3/8) 0

/-- Charge on an interval ending before 1, inside [1,8/3], or past 8/3. -/
def reserve (x : ℝ) : ℝ := (25/64)*min x 1 + arc (min (max x 1) (8/3))

variable {x y : ℝ}

theorem zeta_pos (x : ℝ) : 0 < zeta x :=
  one_div_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))

theorem zeta_le (x : ℝ) : zeta x ≤ 1 :=
  (one_div_le_one_div_of_le zero_lt_one (le_max_right x (1 : ℝ))).trans_eq (one_div_one)

theorem rate_nonneg (x : ℝ) : 0 ≤ rate x := le_max_right _ _

theorem rate_le (x : ℝ) : rate x ≤ 5/8 :=
  max_le (by linarith only [zeta_le x]) (by norm_num)

private theorem arc_gap (hx : 1 ≤ x) (hxy : x ≤ y) :
    (y-x)*(1/x-3/8)*(1/y-3/8) ≤ arc y - arc x := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  have hq : 0 < y := hp.trans_le hxy
  have den : 0 < 8*x*y*(x^2+4*x+1)*(y^2+4*y+1) := by positivity
  have fact :
      (arc y - arc x - (y-x)*(1/x-3/8)*(1/y-3/8)) *
        (8*x*y*(x^2+4*x+1)*(y^2+4*y+1)) =
      3*(y-x)*(6*(x*y+1)*(x-y)^2 + (x+y)*(x-1)^2*(y-1)^2) := by
    unfold arc
    field_simp
    ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ den
  rw [fact]
  have h : 0 ≤ y-x := sub_nonneg.mpr hxy
  positivity

private theorem arc_step (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ 8/3) :
    (y-x)*(1/y-3/8)^2 ≤ arc y - arc x := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  have hq : 0 < y := hp.trans_le hxy
  have ha : 0 ≤ 1/y-3/8 := sub_nonneg.mpr (by
    rw [le_div_iff₀ hq]
    linarith only [hy])
  have hb := sub_le_sub_right (one_div_le_one_div_of_le hp hxy) (3/8)
  rw [sq, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hxy)) ha).trans (arc_gap hx hxy)

theorem reserve_mono (hxy : x ≤ y) : reserve x ≤ reserve y := by
  apply add_le_add (mul_le_mul_of_nonneg_left (min_le_min_right _ hxy) (by norm_num))
  have hs := arc_step (x := min (max x 1) (8/3)) (y := min (max y 1) (8/3))
    (le_min (le_max_right _ _) (by norm_num)) (min_le_min_right _ (max_le_max_right 1 hxy))
    (min_le_right _ _)
  exact sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr (min_le_min_right _
    (max_le_max_right 1 hxy))) (sq_nonneg _)).trans hs)

theorem reserve_zero : reserve 0 = 0 := by norm_num [reserve, arc]

theorem reserve_nonneg (hx : 0 ≤ x) : 0 ≤ reserve x :=
  reserve_zero.ge.trans (reserve_mono hx)

theorem reserve_top (x : ℝ) : reserve x ≤ reserve (8/3) := by
  rcases le_total x (8/3) with h | h
  · exact reserve_mono h
  have h1 : (1 : ℝ) ≤ 8/3 := by norm_num
  apply le_of_eq
  simp only [reserve, min_eq_right (h1.trans h), max_eq_left (h1.trans h),
    min_eq_right h, min_eq_right h1, max_eq_left h1, min_self]

theorem reserve_cost : (1/50 : ℝ) + 81/170 * reserve (8/3) + 3/8 ≤ 52/81 := by
  norm_num [reserve, arc]

theorem reserve_step (hxy : x ≤ y) :
    (y-x) * rate y ^ 2 ≤ reserve y - reserve x := by
  by_cases big : 8/3 ≤ y
  · have he : zeta y ≤ 3/8 := by
      unfold zeta
      rw [div_le_iff₀ (show (0 : ℝ) < max y 1 from zero_lt_one.trans_le (le_max_right _ _))]
      linarith only [big, le_max_left y (1 : ℝ)]
    rw [show rate y = 0 from max_eq_right (sub_nonpos.mpr he)]
    simpa using sub_nonneg.mpr (reserve_mono hxy)
  have mx : max x 1 ≤ max y 1 := max_le_max_right 1 hxy
  have my : max y 1 ≤ 8/3 := max_le (le_of_not_ge big) (by norm_num)
  have z : 3/8 ≤ zeta y := by
    unfold zeta
    rw [le_div_iff₀ (show (0 : ℝ) < max y 1 from zero_lt_one.trans_le (le_max_right _ _))]
    linarith only [my]
  have ha : (max y 1-max x 1) * rate y ^ 2 ≤ arc (max y 1) - arc (max x 1) := by
    rw [rate, max_eq_left (sub_nonneg.mpr z)]
    exact arc_step (le_max_right _ _) mx my
  have hr : rate y ^ 2 ≤ 25/64 := by
    have hh := mul_nonneg (sub_nonneg.mpr (rate_le y))
      (add_nonneg (show (0 : ℝ) ≤ 5/8 by norm_num) (rate_nonneg y))
    linarith only [hh]
  have hb := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr (min_le_min_right (1 : ℝ) hxy))
  have sum : y-x = (min y 1-min x 1)+(max y 1-max x 1) := by
    linarith only [min_add_max x (1 : ℝ), min_add_max y (1 : ℝ)]
  rw [sum, add_mul, reserve, reserve, min_eq_left my, min_eq_left (mx.trans my)]
  linarith only [ha,hb]

end
end ApprovalBound
