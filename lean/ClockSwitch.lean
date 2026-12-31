import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace ClockSwitch

private theorem split_power {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) :
    x ^ r = x ^ (r - 1) * x := by
  have h : r - 1 + 1 ≠ 0 := by simpa only [sub_add_cancel] using hr.ne'
  rw [← Real.rpow_add_one' hx h, sub_add_cancel]

theorem sum_rpow_lt_rpow_add {x y r : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : 1 < r) :
    x ^ r + y ^ r < (x + y) ^ r := by
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have ht : 0 < r - 1 := sub_pos.mpr hr
  rw [split_power hx.le hr₀, split_power hy.le hr₀, split_power (add_pos hx hy).le hr₀,
    mul_add]
  exact add_lt_add
    (mul_lt_mul_of_pos_right (Real.rpow_lt_rpow hx.le (lt_add_of_pos_right x hy) ht) hx)
    (mul_lt_mul_of_pos_right (Real.rpow_lt_rpow hy.le (lt_add_of_pos_left y hx) ht) hy)

theorem rpow_add_lt_sum_rpow {x y r : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hr₀ : 0 < r) (hr : r < 1) : (x + y) ^ r < x ^ r + y ^ r := by
  have ht : r - 1 < 0 := sub_neg.mpr hr
  rw [split_power hx.le hr₀, split_power hy.le hr₀, split_power (add_pos hx hy).le hr₀,
    mul_add]
  exact add_lt_add
    (mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_neg hx (lt_add_of_pos_right x hy) ht) hx)
    (mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_neg hy (lt_add_of_pos_left y hx) ht) hy)

theorem zero_or_zero_of_rpow_eq {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr₀ : 0 < r) (hr : r ≠ 1) (heq : x ^ r + y ^ r = (x + y) ^ r) :
    x = 0 ∨ y = 0 := by
  rcases hx.eq_or_lt with h | hx
  · exact Or.inl h.symm
  rcases hy.eq_or_lt with h | hy
  · exact Or.inr h.symm
  rcases lt_or_gt_of_ne hr with h | h
  · exact False.elim ((rpow_add_lt_sum_rpow hx hy hr₀ h).ne heq.symm)
  · exact False.elim ((sum_rpow_lt_rpow_add hx hy h).ne heq)

end ClockSwitch
