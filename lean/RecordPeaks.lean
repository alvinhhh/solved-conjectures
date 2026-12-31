import RecordLimit
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring

/-! A perturbation inside the floor for every mode, with uniqueness away
from possible integer crossings of the predicted value. -/
noncomputable section
open Real
namespace ForestPeak

theorem perturb {j : ℕ} {u r : ℝ} (hr : 0 < r) (hl : u-1-r < j) (hu : (j : ℝ) < u+r) :
    ∃ η : ℝ, |η| < r ∧ ⌊u+η⌋ = (j : ℤ) := by
  have he : max (-r) ((j : ℝ)-u) < min r ((j : ℝ)+1-u) :=
    max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
  obtain ⟨η, h₁, h₂⟩ := exists_between he
  rcases max_lt_iff.mp h₁ with ⟨h₃, h₄⟩
  rcases lt_min_iff.mp h₂ with ⟨h₅, h₆⟩
  refine ⟨η, abs_lt.mpr ⟨h₃, h₅⟩, Int.floor_eq_iff.mpr ?_⟩
  push_cast
  constructor <;> linarith

theorem root_window {n j : ℕ} (h : IsMode n j) :
    prediction (√(n : ℝ)) - 1 - radius (√(n : ℝ)) < j ∧
    (j : ℝ) < prediction (√(n : ℝ)) + radius (√(n : ℝ)) := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast h.1.trans h.2.1
  exact mode_window h (Real.one_le_sqrt.mpr hn) (Real.sq_sqrt (Nat.cast_nonneg _))

theorem mode_rounding {n j : ℕ} (h : IsMode n j) :
    ∃ η : ℝ, |η| < radius (√(n : ℝ)) ∧
      ⌊√(n : ℝ) + log (√(n : ℝ)) + eulerMascheroniConstant + η⌋ = (j : ℤ) := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast h.1.trans h.2.1
  have hw := root_window h
  exact perturb (radius_pos (Real.one_le_sqrt.mpr hn)) hw.1 hw.2

theorem away_floor {n j : ℕ} (h : IsMode n j)
    (hd : ∀ z : ℤ, radius (√(n : ℝ)) ≤ |prediction (√(n : ℝ)) - z|) :
    ⌊prediction (√(n : ℝ))⌋ = (j : ℤ) := by
  have hw := root_window h
  have h₁ := hd j
  have h₂ := hd ((j : ℤ)+1)
  push_cast at h₁ h₂
  apply Int.floor_eq_iff.mpr
  push_cast
  constructor
  · by_contra! ht
    rw [abs_of_neg (sub_neg.mpr ht)] at h₁
    linarith only [hw.2, h₁]
  by_contra! ht
  rw [abs_of_nonneg (sub_nonneg.mpr ht)] at h₂
  linarith only [hw.1, h₂]

theorem unique_away {n : ℕ} (hn : 1 ≤ n)
    (hd : ∀ z : ℤ, radius (√(n : ℝ)) ≤ |prediction (√(n : ℝ)) - z|) :
    ∃! j, IsMode n j := by
  obtain ⟨j, hj⟩ := exists_mode hn
  refine ⟨j, hj, fun i hi => ?_⟩
  exact_mod_cast (away_floor hi hd).symm.trans (away_floor hj hd)

open Filter
open scoped Topology

theorem eventual_rounding {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, IsMode n j →
      ∃ η : ℝ, |η| < ε ∧
        ⌊√(n : ℝ) + log (√(n : ℝ)) + eulerMascheroniConstant + η⌋ = (j : ℤ) := by
  filter_upwards [radius_root_limit.eventually (gt_mem_nhds hε)] with n hn
  intro j h
  obtain ⟨η, h₁, h₂⟩ := mode_rounding h
  exact ⟨η, h₁.trans hn, h₂⟩

end ForestPeak
