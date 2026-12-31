import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

namespace ClockNormalize

theorem normalize {n : ℕ} (g : (Option (Fin n) → ℝ) →L[ℝ] ℝ)
    (hp : ∀ x, (∀ i, 0 < x i) → 0 < g x)
    (hn : ∀ x, (∀ i, 0 ≤ x i) → 0 ≤ g x)
    (z : Option (Fin n) → ℝ) (hz : ∀ i, 0 < z (some i)) (hle : g z ≤ 0) :
    ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧
      ∀ x, g x ≤ 0 → (∑ i, w i * x (some i)) ≤ -x none := by
  let e : Option (Fin n) → Option (Fin n) → ℝ := fun j => Pi.single j 1
  have hnonneg (j : Option (Fin n)) : 0 ≤ g (e j) := by
    apply hn
    intro k
    by_cases h : k = j <;> simp [e, h]
  have hpos : 0 < g (e none) := by
    apply lt_of_le_of_ne (hnonneg none)
    intro hzero
    have h := hp (z + (1 - z none) • e none) (by
      intro j
      cases j with
      | none =>
        simp only [Pi.add_apply, Pi.smul_apply, e, Pi.single_eq_same, smul_eq_mul, mul_one]
        linarith
      | some i => simpa [e] using hz i)
    rw [map_add, map_smul, ← hzero, smul_zero, add_zero] at h
    exact (not_lt_of_ge hle) h
  refine ⟨fun i => g (e (some i)) / g (e none),
    fun i => div_nonneg (hnonneg (some i)) hpos.le, ?_⟩
  intro x hx
  have decomp : (∑ j, x j • e j) = x := by
    funext k
    simp [Finset.sum_apply, e, Pi.single_apply, smul_eq_mul, mul_ite]
  have hexp := congrArg g decomp
  rw [map_sum, Fintype.sum_option] at hexp
  simp only [map_smul, smul_eq_mul] at hexp
  calc
    (∑ i, g (e (some i)) / g (e none) * x (some i)) =
        (∑ i, x (some i) * g (e (some i))) / g (e none) := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i _
          rw [div_mul_eq_mul_div, mul_comm (g (e (some i)))]
    _ ≤ -x none := by
      rw [div_le_iff₀ hpos]
      linarith only [hexp, hx]

end ClockNormalize
