import HyperCounts
import HyperNewton
import HyperMonotone
import Mathlib.Tactic.Linarith

/-! From finitely many differences at an affine endpoint to an entire band
of exact counts. In the hypergeometric experiment, n is the population,
k the sample size and i the size of the prescribed set. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace HyperMean
open Finset
open scoped fwdDiff

def cdf (n k i j : ℕ) : ℝ :=
  (∑ t ∈ range (j+1), (i.choose t : ℝ) * ((n-i).choose (k-t) : ℝ)) / (n.choose k : ℝ)

theorem lower_band (a b c : ℝ) {n k i j N₀ : ℕ}
    (hk : k ≤ n) (hi : i ≤ n) (hj : j ≤ i) (hjk : j ≤ k)
    (hn : N₀ ≤ n) (hl : (k : ℝ) ≤ a * n + b)
    (hr : a * n + b ≤ (n : ℝ) - i)
    (hpos : ∀ s : ℕ, s ≤ i → 0 < Δ_[(1 : ℝ)]^[s]
      (fun N : ℝ => raw N (a * N + b) i j - c * fall N i) (N₀ : ℝ)) :
    c < cdf n k i j := by
  unfold cdf
  rw [← raw_div_fall_swap hk hi hj hjk, lt_div_iff₀ (fall_pos hi)]
  have hmono := raw_antitone n k (a * n + b) i j
    (by exact_mod_cast hjk) hl (by linarith only [hr])
  exact lt_of_lt_of_le (sub_pos.mp (lower_gap_pos a b c hj hpos hn)) hmono

theorem upper_band (a b c : ℝ) {n k i j N₀ : ℕ}
    (hk : k ≤ n) (hi : i ≤ n) (hj : j ≤ i) (hjk : j ≤ k)
    (hn : N₀ ≤ n) (hl : (j : ℝ) ≤ a * n + b) (hr : a * n + b ≤ (k : ℝ))
    (hroom : i ≤ n - k)
    (hpos : ∀ s : ℕ, s ≤ i → 0 < Δ_[(1 : ℝ)]^[s]
      (fun N : ℝ => (1 - c) * fall N i - raw N (a * N + b) i j) (N₀ : ℝ)) :
    c < 1 - cdf n k i j := by
  have hni : (i : ℝ) ≤ (n : ℝ) - k := by
    rw [← Nat.cast_sub hk]
    exact_mod_cast hroom
  have hmono := raw_antitone n (a * n + b) k i j hl hr hni
  have hraw : raw n k i j < (1 - c) * fall n i :=
    lt_of_le_of_lt hmono (sub_pos.mp (upper_gap_pos a b c hj hpos hn))
  have hdiv := (div_lt_iff₀ (fall_pos hi)).mpr hraw
  unfold cdf
  rw [← raw_div_fall_swap hk hi hj hjk]
  linarith only [hdiv]

#print axioms cdf
#print axioms lower_band
#print axioms upper_band

end HyperMean
