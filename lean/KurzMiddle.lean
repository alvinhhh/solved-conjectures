import KurzGame
import KurzCount
import KurzTotal
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Positivity

namespace Kurz
open Finset

theorem swings (m : ℕ) (hp : 0 < m) :
    ∑ i, raw (weight m) (quota m) i = (m : ℚ) * (Nat.choose (2*m) m : ℚ) := by
  apply raw_total m hp (card_voters m) _ _ _ _ (swing_levels m hp)
  · unfold quota
    positivity
  · rw [total_weight m hp]
    unfold quota
    omega

/-- One high and one low voter separate exactly the balanced predecessor sets. -/
theorem excess (k m : ℕ) (hm : m = 2*k+1) (a : Fin m) :
    raw (weight m) (quota m) (.inl a) - raw (weight m) (quota m) (.inr a)
      = 2 * (Nat.choose (2*k) k : ℚ)^2 := by
  rw [raw_diff _ _ _ _ (by simp) (by simp only [weight]; omega),
      ← balanced_count k m hm a]
  congr 1
  refine sum_congr rfl ?_
  intro S _
  simp only [separates k m hm a S]

/-- The central-layer rule gives the same normalized vector for the two indices. -/
theorem indices (m : ℕ) (hp : 0 < m) (i : Voter m) :
    raw (weight m) (quota m) i / (∑ j, raw (weight m) (quota m) j) =
      VoteScale.index (weight m) (quota m) i := by
  have hc : 0 < Nat.choose (2*m) m := Nat.choose_pos (by omega)
  rw [swings m hp, div_eq_iff (by positivity)]
  exact (index_raw m hp (card_voters m) _ _ (swing_levels m hp) i).symm

#print axioms swings
#print axioms excess
#print axioms indices
end Kurz
