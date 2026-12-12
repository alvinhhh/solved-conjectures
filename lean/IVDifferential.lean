import IVEvent

noncomputable section
namespace Inverse

theorem Event.differentiable {q : ℝ → ℝ} (h : Event q) : Differentiable ℝ q := by
  induction h with
  | zero => exact differentiable_const _
  | one => exact differentiable_const _
  | split _ _ _ ha hb =>
    exact (((differentiable_const _).sub differentiable_id).mul ha).add
      (differentiable_id.mul hb)

private theorem probability_nonneg {q : ℝ → ℝ} (h : Event q)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) : 0 ≤ q t := by
  induction h with
  | zero => exact le_rfl
  | one => exact zero_le_one
  | split _ _ _ ha hb =>
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) ha) (mul_nonneg ht.1.le hb)

-- Conditioning adds t(1−t)(b−a) to the average derivative bound. This pays
-- for the change of slope between any two adjacent lines in the minimum.
private theorem low_split {t a b : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    low t ((1-t)*a + t*b) ≤ (1-t)*low t a + t*low t b + t*(1-t)*(b-a) := by
  let x := (1-t)*a + t*b
  have f : low t x ≤ 2*(1-t)*x := min_le_left _ _
  have g : low t x ≤ t^2 + (1-2*t)*x :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have k : low t x ≤ t*(1-x) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have r := sub_nonneg.mpr ht.2.le
  have s := ht.1.le
  have u := mul_nonneg (mul_nonneg s r) (sub_nonneg.mpr hab)
  have v := mul_nonneg s u
  have w := mul_nonneg r u
  have z := mul_nonneg (sq_nonneg (1-t)) ha
  have f₀ := mul_le_mul_of_nonneg_left f r
  have f₁ := mul_le_mul_of_nonneg_left f s
  have g₀ := mul_le_mul_of_nonneg_left g r
  have g₁ := mul_le_mul_of_nonneg_left g s
  have k₀ := mul_le_mul_of_nonneg_left k r
  have k₁ := mul_le_mul_of_nonneg_left k s
  dsimp [x] at f g k f₀ f₁ g₀ g₁ k₀ k₁
  have choice (y : ℝ) : low t y = 2*(1-t)*y ∨
      low t y = t^2+(1-2*t)*y ∨ low t y = t*(1-y) := by
    unfold low
    rcases min_choice (2*(1-t)*y) (min (t^2+(1-2*t)*y) (t*(1-y))) with h | h
    · exact Or.inl h
    · rw [h]
      exact Or.inr (min_choice _ _)
  rcases choice a with h₀ | h₀ | h₀ <;> rcases choice b with h₁ | h₁ | h₁ <;> rw [h₀,h₁]
  · linarith only [f,u]
  · linarith only [f₀,g₁]
  · linarith only [g,z]
  · linarith only [g₀,f₁,u]
  · linarith only [g,u]
  · linarith only [g₀,k₁,v]
  · linarith only [k₀,f₁,u,w]
  · linarith only [k₀,g₁,u,w]
  · linarith only [k,u]

theorem Event.slope {q : ℝ → ℝ} (h : Event q)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    low t (q t) ≤ t * (1-t) * deriv q t := by
  induction h with
  | zero =>
    simp only [deriv_const, mul_zero]
    exact (min_le_left _ _).trans (by simp)
  | one =>
    simp only [deriv_const, mul_zero]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (by simp))
  | @split a b ha hb hab ia ib =>
    have d : HasDerivAt (fun u => (1-u) * a u + u * b u)
        ((0-1)*a t + (1-t)*deriv a t + (1*b t + t*deriv b t)) t :=
      ((((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)).mul
      (ha.differentiable t).hasDerivAt).add
      ((hasDerivAt_id' t).mul (hb.differentiable t).hasDerivAt))
    refine (low_split ht (probability_nonneg ha ht) (hab t ⟨ht.1.le,ht.2.le⟩)).trans ?_
    rw [d.deriv]
    linarith only [mul_le_mul_of_nonneg_left ia (sub_nonneg.mpr ht.2.le),
      mul_le_mul_of_nonneg_left ib ht.1.le]

end Inverse

#print axioms Inverse.Event.differentiable
#print axioms Inverse.Event.slope
