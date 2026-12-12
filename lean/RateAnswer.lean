import RateProduct
import RateBalance
import RateScore
import RateVector

/-! A constant basic increment can reverse the local sign of the
density likelihood ratio of independent exponential maxima. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace ParallelRates
open Set Filter Topology

def density {m : ℕ} (r : Fin (m+1) → ℝ) : ℝ → ℝ := deriv (productCDF r)

def LR {m : ℕ} (r s : Fin (m+1) → ℝ) : Prop :=
  MonotoneOn (fun t => density r t / density s t) (Ioi 0)

theorem rates_cdf (m : ℕ) (a b t : ℝ) :
    maximumCDF (rates m a b) t = block a b m t := by
  rw [maximumCDF, Fin.prod_univ_succ]
  simp [rates, block]

theorem rates_density (m : ℕ) {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    density (rates m a b) t = deriv (block a b m) t := by
  have eq : productCDF (rates m a b) =ᶠ[𝓝 t] block a b m := by
    filter_upwards [eventually_gt_nhds ht] with y hy
    rw [product_cdf _ (rates_pos m ha hb) hy, rates_cdf]
  exact eq.deriv_eq

/-- An exact counterexample in every dimension m+1 above the stated bound.
The monotonicity conclusion itself fails on positive times. -/
theorem counterexamples (m : ℕ) (hm : 9586981 ≤ m) :
    ∃ r s : Fin (m+1) → ℝ,
      (∀ i, 0 < r i) ∧ Monotone r ∧ (∀ i, 0 < s i) ∧ Monotone s ∧
      (∀ i, s i = r i + 1) ∧ Basic (fun i => s i - r i) ∧ LLarger r s ∧
      (∀ t : ℝ, 0 < t → 0 < density r t ∧ 0 < density s t) ∧
      deriv (fun t => density r t / density s t) (Real.log 2) < 0 ∧
      ¬ LR r s := by
  obtain ⟨b, hb, he⟩ := balance m hm
  have hM : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hb0 : 0 < b := by linarith
  have hb1 : 0 < b + 1 := by linarith
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hone : (1 : ℝ) + 1 = 2 := by norm_num
  let r := rates m 1 b
  let s := rates m 2 (b+1)
  have hr (t : ℝ) (ht : 0 < t) :
      density r t / density s t = densityRatio m b t := by
    dsimp only [r, s, densityRatio]
    rw [rates_density m zero_lt_one hb0 ht, rates_density m h2 hb1 ht]
  refine ⟨r, s, rates_pos m zero_lt_one hb0, rates_sorted m (by linarith),
    rates_pos m h2 hb1, rates_sorted m (by linarith), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0 <;> norm_num [s, r, rates, hi]
  · simpa only [hone] using common_basic m 1 b
  · simpa only [hone] using common_shift m 1 b
  · intro t ht
    dsimp only [r, s]
    rw [rates_density m zero_lt_one hb0 ht, rates_density m h2 hb1 ht]
    exact ⟨density_pos m zero_lt_one hb0 ht, density_pos m h2 hb1 ht⟩
  · have eq : (fun t => density r t / density s t) =ᶠ[𝓝 (Real.log 2)] densityRatio m b := by
      filter_upwards [eventually_gt_nhds (Real.log_pos (by norm_num : (1 : ℝ) < 2))] with t ht
      exact hr t ht
    rw [eq.deriv_eq]
    exact ratio_deriv_neg hM hb he
  · intro h
    apply ratio_fails hM hb he
    intro x hx y hy hxy
    rw [← hr x hx, ← hr y hy]
    exact h hx hy hxy

#print axioms rates_cdf
#print axioms rates_density
#print axioms counterexamples
end ParallelRates
