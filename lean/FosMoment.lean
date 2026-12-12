import SSIScore

/-! Centered moments of a weighted Bernoulli subset. -/

namespace Fos
open SSI Finset
noncomputable section

variable {α : Type} [DecidableEq α]

private def expect (w : α → ℝ) (U : Finset α) (t : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ S ∈ U.powerset, mass U (fun _ => t) S * f (W w S - t * W w U)

private theorem expect_add (w : α → ℝ) (U : Finset α) (t : ℝ) (f g : ℝ → ℝ) :
    expect w U t (fun x => f x + g x) = expect w U t f + expect w U t g := by
  simp only [expect, mul_add, sum_add_distrib]

private theorem expect_mul (w : α → ℝ) (U : Finset α) (t c : ℝ) (f : ℝ → ℝ) :
    expect w U t (fun x => c * f x) = c * expect w U t f := by
  unfold expect
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem expect_const (w : α → ℝ) (U : Finset α) (t c : ℝ) :
    expect w U t (fun _ => c) = c := by
  rw [expect, ← sum_mul, mass_sum, one_mul]

private theorem expect_insert (w : α → ℝ) {U : Finset α} {i : α} (hi : i ∉ U)
    (t : ℝ) (f g : ℝ → ℝ)
    (hg : ∀ x, (1-t) * f (x - t * w i) + t * f (x + (1-t) * w i) = g x) :
    expect w (insert i U) t f = expect w U t g := by
  unfold expect
  rw [mass_pair _ hi]
  refine sum_congr rfl fun S hS => ?_
  have hiS : i ∉ S := fun h => hi (mem_powerset.mp hS h)
  have e₁ : W w S - t * W w (insert i U) = W w S - t * W w U - t * w i := by
    simp only [W, sum_insert hi]
    ring
  have e₂ : W w (insert i S) - t * W w (insert i U) =
      W w S - t * W w U + (1-t) * w i := by
    simp only [W, sum_insert hiS, sum_insert hi]
    ring
  rw [e₁, e₂, hg]

private theorem fourth_step (t a Q : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hQ : 0 ≤ Q) :
    3*Q^2 + 6*(t*(1-t))*a^2 * (t*(1-t)*Q) +
      t*(1-t)*((1-t)^3+t^3)*a^4 ≤ 3*(a^2 + Q)^2 := by
  have h₀ := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have h₁ : t*(1-t) ≤ 1 := by
    calc
      _ ≤ 1*(1-t) := mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr ht.2)
      _ ≤ 1 := by rw [one_mul]; exact sub_le_self 1 ht.1
  have h₂ : (t*(1-t))^2 ≤ 1 := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_right h₁ h₀).trans (by rw [one_mul]; exact h₁)
  have h₃ : t*(1-t) - 3*(t*(1-t))^2 ≤ 3 :=
    (sub_le_self _ (mul_nonneg (by norm_num) (sq_nonneg _))).trans (h₁.trans (by norm_num))
  calc
    _ = 3*Q^2 + (6*a^2*Q) * (t*(1-t))^2 + a^4 * (t*(1-t) - 3*(t*(1-t))^2) := by ring
    _ ≤ 3*Q^2 + (6*a^2*Q) * 1 + a^4 * 3 := by
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hQ)))
        (mul_le_mul_of_nonneg_left h₃ (by rw [show (4 : ℕ) = 2*2 by rfl, pow_mul]; exact sq_nonneg _))
    _ = _ := by ring

theorem moments (w : α → ℝ) (U : Finset α) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let M := mass U (fun _ => t)
    let Z := fun S => W w S - t * W w U
    let Q := ∑ i ∈ U, (w i)^2
    (∑ S ∈ U.powerset, M S * Z S) = 0 ∧
    (∑ S ∈ U.powerset, M S * (Z S)^2) = t*(1-t)*Q ∧
    (∑ S ∈ U.powerset, M S * (Z S)^4) ≤ 3*Q^2 := by
  change expect w U t (fun x => x) = 0 ∧
    expect w U t (fun x => x^2) = t*(1-t)*(∑ i ∈ U, (w i)^2) ∧
    expect w U t (fun x => x^4) ≤ 3*(∑ i ∈ U, (w i)^2)^2
  induction U using Finset.induction_on with
  | empty => simp [expect, W]
  | @insert i U hi ih =>
    obtain ⟨h₁, h₂, h₄⟩ := ih
    rw [sum_insert hi]
    refine ⟨?_, ?_, ?_⟩
    · exact (expect_insert w hi t (fun x => x) (fun x => x) (by intro x; ring)).trans h₁
    · rw [expect_insert w hi t (fun x => x^2) (fun x => x^2 + t*(1-t)*(w i)^2)
        (by intro x; ring), expect_add, expect_const, h₂]
      ring
    · rw [expect_insert w hi t (fun x => x^4)
        (fun x => x^4 + 6*(t*(1-t))*(w i)^2 * x^2 + 4*(t*(1-t))*(1-2*t)*(w i)^3 * x +
          t*(1-t)*((1-t)^3+t^3)*(w i)^4) (by intro x; ring),
        expect_add, expect_add, expect_add, expect_const, expect_mul, expect_mul, h₁, h₂,
        mul_zero, add_zero]
      exact (add_le_add (add_le_add h₄ le_rfl) le_rfl).trans
        (fourth_step t (w i) _ ht (sum_nonneg fun _ _ => sq_nonneg _))

end
end Fos

#print axioms Fos.moments
