import SketchMix
import SketchBasis
import SketchMask
import SketchLift

/-! The region of optimal truncation along every compressed sequence of growing ranks.
The inclusion at opposite signs follows Cung, Girish and Telatar, Theorem 1. -/

open Filter Topology
noncomputable section
namespace SketchLimit

variable {n k : ℕ} {p q : ℝ}

theorem optimal_opposite (h : k ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (hne : p ≠ q) (hs : rho p * rho q ≤ 0) :
    Best h p q := by
  intro C D
  obtain ⟨e, w, hcw⟩ := coordinate_basis C
  obtain ⟨K, hK⟩ := random_masks hp hq e w (switch_bits hp hq hs hne)
  apply lift_kernel h C D K.weight K.nonneg K.total
  intro r hr f
  exact (hcw r f).trans (hK r hr f).symm

/-- A cutoff uniform over all lengths n with actual compression. -/
theorem limit_region (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hne : p ≠ q) :
    ∀ᶠ k : ℕ in atTop, ∀ (n : ℕ) (h : k < n),
      Best h.le p q ↔ rho p * rho q ≤ 0 := by
  rcases le_or_gt (rho p * rho q) 0 with hs | hs
  · exact Eventually.of_forall fun _ _ h =>
      ⟨fun _ => hs, fun _ => optimal_opposite h.le hp hq hne hs⟩
  · filter_upwards [same_side_exclusion hp hq hne hs] with k hk
    intro n h
    exact iff_of_false (hk n h) (not_le.mpr hs)

theorem convergence {rank length : ℕ → ℕ} (hg : Tendsto rank atTop atTop)
    (hc : ∀ i, rank i < length i)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hne : p ≠ q) :
    ∀ᶠ i in atTop, Best (hc i).le p q ↔ rho p * rho q ≤ 0 := by
  filter_upwards [hg.eventually (limit_region hp hq hne)] with i hi
  exact hi _ (hc i)

#print axioms optimal_opposite
#print axioms limit_region
#print axioms convergence

end SketchLimit
