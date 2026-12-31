import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

namespace ClockWeights

variable {n : ℕ}

theorem weighted_sufficiency (w P Q : Fin n → ℝ) (F G : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hPQ : ∀ i, Q i ≤ P i)
    (hF : (∑ i, w i * P i) ≤ F) (hG : G ≤ ∑ i, w i * Q i) :
    G ≤ F := by
  exact hG.trans ((Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hPQ i) (hw i)).trans hF)

private theorem exchange {X : Type*} (s : Finset X) (a : X → ℝ)
    (w : Fin n → ℝ) (p : X → Fin n → ℝ) :
    (∑ i, w i * ∑ x ∈ s, a x * p x i) =
      ∑ x ∈ s, a x * ∑ i, w i * p x i := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro i _
  exact mul_left_comm _ _ _

theorem dual_sufficiency {X Y : Type*} (s : Finset X) (t : Finset Y)
    (a : X → ℝ) (b : Y → ℝ) (f : X → ℝ) (g : Y → ℝ)
    (p : X → Fin n → ℝ) (q : Y → Fin n → ℝ) (w : Fin n → ℝ)
    (ha : ∀ x ∈ s, 0 ≤ a x) (hb : ∀ y ∈ t, 0 ≤ b y)
    (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ x ∈ s, (∑ i, w i * p x i) ≤ f x)
    (hg : ∀ y ∈ t, g y ≤ ∑ i, w i * q y i)
    (hcoord : ∀ i, (∑ y ∈ t, b y * q y i) ≤ ∑ x ∈ s, a x * p x i) :
    (∑ y ∈ t, b y * g y) ≤ ∑ x ∈ s, a x * f x := by
  refine weighted_sufficiency w (fun i => ∑ x ∈ s, a x * p x i)
    (fun i => ∑ y ∈ t, b y * q y i) _ _ hw hcoord ?_ ?_
  · rw [exchange s a w p]
    exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hf x hx) (ha x hx)
  · rw [exchange t b w q]
    exact Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hg y hy) (hb y hy)

end ClockWeights
