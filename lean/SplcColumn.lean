import SplcMap

/-! A permutation-invariant retraction of nonnegative vectors onto price columns. -/
noncomputable section
namespace SplcMarket

variable {I : Type} [Fintype I]

/-- If the total is too large, divide by it. If it is too small, share
the missing mass equally. Both prescriptions fix unit-sum vectors. -/
def balance (v : I → ℝ) (i : I) :=
  let S := ∑ j, v j
  v i / max 1 S + (max 1 S - S) / Fintype.card I

theorem balance_nonneg {v : I → ℝ} (hv : ∀ i, 0 ≤ v i) (i : I) : 0 ≤ balance v i :=
  add_nonneg (div_nonneg (hv i) (le_trans zero_le_one (le_max_left ..)))
    (div_nonneg (sub_nonneg.mpr (le_max_right ..)) (Nat.cast_nonneg _))

theorem balance_fixed {v : I → ℝ} (hs : ∑ i, v i = 1) (i : I) :
    balance v i = v i := by
  simp [balance, hs]

theorem balance_sum [Nonempty I] (v : I → ℝ) : ∑ i, balance v i = 1 := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := by positivity
  have divide (r : ℝ) : (∑ i, v i / r) = (∑ i, v i) / r := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  simp only [balance, Finset.sum_add_distrib, divide, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rcases le_total (∑ i, v i) 1 with h | h
  · rw [max_eq_left h, div_one, mul_div_cancel₀ _ hn]
    ring
  · rw [max_eq_right h, div_self (zero_lt_one.trans_le h).ne']
    simp

private theorem split_mass (x y : ℝ) :
    |max 1 x - max 1 y| + |(max 1 x - x) - (max 1 y - y)| = |x - y| := by
  rcases le_total x 1 with hx | hx <;> rcases le_total y 1 with hy | hy
  · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero, zero_add,
      show 1 - x - (1 - y) = y - x by ring, abs_sub_comm]
  · rw [max_eq_left hx, max_eq_right hy, sub_self, sub_zero,
      abs_of_nonpos (sub_nonpos.mpr hy), abs_of_nonneg (sub_nonneg.mpr hx),
      abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]
    ring
  · rw [max_eq_right hx, max_eq_left hy, sub_self, zero_sub, abs_neg,
      abs_of_nonneg (sub_nonneg.mpr hx), abs_of_nonneg (sub_nonneg.mpr hy),
      abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]
    ring
  · simp only [max_eq_right hx, max_eq_right hy, sub_self, abs_zero, add_zero]

private theorem quotient_gap {x y a b : ℝ} (hy : 0 ≤ y) (hyb : y ≤ b)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |x / a - y / b| ≤ |x - y| + |a - b| := by
  have hb' := zero_lt_one.trans_le hb
  have h₁ : |y / b| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hy hb'.le), div_le_iff₀ hb', one_mul]
    exact hyb
  have e : a * (x / a - y / b) = x - y + (b - a) * (y / b) := by
    rw [mul_sub, mul_div_cancel₀ _ (zero_lt_one.trans_le ha).ne', sub_mul, mul_div_cancel₀ _ hb'.ne']
    ring
  calc
    _ ≤ a * |x / a - y / b| := le_mul_of_one_le_left (abs_nonneg _) ha
    _ = |x - y + (b - a) * (y / b)| := by rw [← e, abs_mul, abs_of_pos (zero_lt_one.trans_le ha)]
    _ ≤ |x - y| + |(b - a) * (y / b)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_sub_comm b]
      exact add_le_add_right (mul_le_of_le_one_right (abs_nonneg _) h₁) _

theorem balance_lip [Nonempty I] {v w : I → ℝ} {δ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i, |v i - w i| ≤ δ) (i : I) :
    |balance v i - balance w i| ≤ (1 + Fintype.card I : ℝ) * δ := by
  let a := ∑ j, v j
  let b := ∑ j, w j
  have h₀ : w i ≤ max 1 b :=
    (Finset.single_le_sum (f := w) (fun j _ => hw j) (Finset.mem_univ i)).trans
      (le_max_right _ b)
  have h₁ := quotient_gap (hw i) h₀ (le_max_left 1 a) (le_max_left 1 b) (x := v i)
  have h₂ : |a - b| ≤ (Fintype.card I : ℝ) * δ := by
    unfold a b
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (s := Finset.univ) fun j _ => h j).trans_eq (by simp))
  have hn : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have h₃ : |(max 1 a - a) / Fintype.card I - (max 1 b - b) / Fintype.card I| ≤
      |(max 1 a - a) - (max 1 b - b)| := by
    rw [← sub_div, abs_div, abs_of_pos (zero_lt_one.trans_le hn)]
    exact div_le_self (abs_nonneg _) hn
  unfold balance
  dsimp only
  rw [add_sub_add_comm]
  apply (abs_add_le _ _).trans
  change |v i / max 1 a - w i / max 1 b| + _ ≤ _
  linarith only [h i, h₁, h₂, h₃, split_mass a b]

end SplcMarket
end

#print axioms SplcMarket.balance
#print axioms SplcMarket.balance_nonneg
#print axioms SplcMarket.balance_fixed
#print axioms SplcMarket.balance_sum
#print axioms SplcMarket.balance_lip
