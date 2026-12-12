import ClockFormula

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace BernoulliClock
open Finset

/-- The density basis in the paper has indices k+1 with k ranging from 0 to n. -/
def DensityExpansion (S : Set ℝ) (n : ℕ) (c : ℝ) (v : ℕ → ℝ) : Prop :=
  ∀ x ∈ S, (∑ k ∈ range (n+1), v k * basisDensity n k x) = 1 - c * normalized n x

private theorem density_equiv (S : Set ℝ) (n : ℕ) (c : ℝ) (v : ℕ → ℝ) :
    DensityExpansion S n c v ↔ BernsteinExpansion S n c (fun i => v i * (n+1:ℝ)) := by
  simp only [DensityExpansion, BernsteinExpansion, basisDensity, mul_assoc]

theorem density_multiplier {S : Set ℝ} {n : ℕ} {c : ℝ} :
    (∃ v : ℕ → ℝ, (∀ k ≤ n, 0 ≤ v k) ∧ DensityExpansion S n c v) ↔ Admissible S n c := by
  constructor
  · rintro ⟨v,hv,he⟩
    exact ⟨_,fun i hi => mul_nonneg (hv i hi) (by positivity),
      (density_equiv _ _ _ _).mp he⟩
  · rintro ⟨w,hw,he⟩
    refine ⟨fun i => w i / (n+1:ℝ), fun i hi => div_nonneg (hw i hi) (by positivity),
      (density_equiv _ _ _ _).mpr ?_⟩
    simpa only [div_mul_cancel₀ _ (show (n+1:ℝ) ≠ 0 by positivity)] using he

theorem density_coefficient {S : Set ℝ} (hS : Set.Ioo (0:ℝ) 1 ⊆ S)
    {n : ℕ} {c : ℝ} {v : ℕ → ℝ} (hv : DensityExpansion S n c v)
    {k : ℕ} (hk : k ≤ n) : v k = row n c k / (n+1 : ℝ) :=
  (eq_div_iff (by positivity : (n+1:ℝ) ≠ 0)).mpr
    (row_unique hS ((density_equiv _ _ _ _).mp hv) hk)

theorem density_sum {S : Set ℝ} (hS : Set.Ioo (0:ℝ) 1 ⊆ S)
    {n : ℕ} (hn : 1 ≤ n) {c : ℝ} {v : ℕ → ℝ} (hv : DensityExpansion S n c v) :
    (∑ i ∈ range (n+1), v i) = 1 := by
  have hr : ∑ i ∈ range (n+1), (raw n i:ℝ) = 0 := by exact_mod_cast raw_sum hn
  rw [sum_congr rfl (fun i hi => density_coefficient hS hv (Nat.le_of_lt_succ (mem_range.mp hi)))]
  simp only [row, ← Finset.sum_div, sum_sub_distrib, ← Finset.mul_sum, hr, mul_zero,
    zero_div, sub_zero, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_succ]
  exact div_self (show (n+1:ℝ) ≠ 0 by positivity)

/-- Greatest real multiplier, all zeros and normalization, using the paper's density basis. -/
theorem clock_maximum {n : ℕ} (hn : 1 ≤ n) {S : Set ℝ} (hS : Set.Ioo (0:ℝ) 1 ⊆ S) :
    IsGreatest {c : ℝ | ∃ v : ℕ → ℝ, (∀ k ≤ n, 0 ≤ v k) ∧ DensityExpansion S n c v}
      (threshold n) ∧
    ∀ v : ℕ → ℝ, DensityExpansion S n (threshold n) v →
      (∑ k ∈ range (n+1), v k) = 1 ∧
        ∀ k ≤ n, 0 ≤ v k ∧ (v k = 0 ↔ PeakAt n k) := by
  constructor
  · simp_rw [density_multiplier]
    exact (question_3_8 hn hS).2.1
  · intro v hv
    refine ⟨density_sum hS hn hv, ?_⟩
    intro k hk
    rw [density_coefficient hS hv hk]
    have ht := threshold_row hn hk
    refine ⟨div_nonneg ht.1 (by positivity), ?_⟩
    rw [div_eq_zero_iff, or_iff_left (show (n+1:ℝ) ≠ 0 by positivity), ht.2]

#print axioms DensityExpansion
#print axioms density_multiplier
#print axioms density_coefficient
#print axioms density_sum
#print axioms clock_maximum
end BernoulliClock
