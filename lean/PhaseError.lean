import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

namespace PhaseError

/-- Conditioning on survival amplifies the exceptional error by at most
the reciprocal of the surviving mass. The weights need no normalization. -/
theorem survival_weighted_error {ι : Type*} [Fintype ι]
    (p u d b : ι → ℝ) {ε M δ c : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1)
    (hb : ∀ i, 0 ≤ b i) (hM : 0 ≤ M) (hc : 0 < c)
    (hmass : c ≤ ∑ i, p i * u i) (hbad : (∑ i, p i * b i) ≤ δ)
    (hd : ∀ i, |d i| ≤ ε + M * b i) :
    |(∑ i, p i * u i * d i) / (∑ i, p i * u i)| ≤ ε + M * δ / c := by
  have hδ : 0 ≤ δ :=
    le_trans (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hb i)) hbad
  have hscale : M * δ ≤ M * δ / c * (∑ i, p i * u i) := by
    calc
      M * δ = M * δ / c * c := (div_mul_cancel₀ _ hc.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass (div_nonneg (mul_nonneg hM hδ) hc.le)
  have bound (f : ι → ℝ) (hf : ∀ i, f i ≤ ε + M * b i) :
      (∑ i, p i * u i * f i) ≤ (ε + M * δ / c) * (∑ i, p i * u i) := by
    calc
      _ ≤ ∑ i, (ε * (p i * u i) + M * (p i * b i)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hpu : p i * u i ≤ p i := mul_le_of_le_one_right (hp i) (hu i).2
        calc
          _ ≤ p i * u i * (ε + M * b i) :=
            mul_le_mul_of_nonneg_left (hf i) (mul_nonneg (hp i) (hu i).1)
          _ = ε * (p i * u i) + M * (p i * u i * b i) := by ring
          _ ≤ _ := add_le_add le_rfl
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpu (hb i)) hM)
      _ = ε * (∑ i, p i * u i) + M * (∑ i, p i * b i) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hbad hM).trans hscale)
  have hpos := hc.trans_le hmass
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  refine abs_le.mpr ⟨?_, bound d (fun i => (le_abs_self _).trans (hd i))⟩
  have hneg := bound (fun i => -d i) (fun i => (neg_le_abs _).trans (hd i))
  simp only [mul_neg, Finset.sum_neg_distrib] at hneg
  simpa only [neg_neg] using neg_le_neg hneg


end PhaseError
