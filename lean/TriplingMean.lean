import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Averages of nonincreasing rewards over windows

`avg_mono`: shifting either endpoint of a window to the right does not increase its average.
-/

namespace Tripling

open Finset

/-- Total reward over the half-open window `[a, b)`. -/
noncomputable def window (s : ℕ → ℝ) (a b : ℕ) : ℝ := ∑ t ∈ Ico a b, s t

theorem window_split (s : ℕ → ℝ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    window s a c = window s a b + window s b c :=
  (sum_Ico_consecutive s hab hbc).symm

theorem window_mono (s : ℕ → ℝ) (hs : ∀ i, 0 ≤ s i) {a b c d : ℕ} (hac : a ≤ c)
    (hdb : d ≤ b) : window s c d ≤ window s a b :=
  sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico hac hdb) fun i _ _ => hs i

/-- Cross-multiplied comparison of two adjacent windows. -/
private theorem adjacent_cross (s : ℕ → ℝ) (hs : AntitoneOn s (Set.Ici 1)) {a m d : ℕ}
    (ha : 1 ≤ a) (ham : a ≤ m) :
    window s m d * ((m - a : ℕ) : ℝ) ≤ window s a m * ((d - m : ℕ) : ℝ) := by
  have hm : m ∈ Set.Ici 1 := ha.trans ham
  have hlo : ((m - a : ℕ) : ℝ) * s m ≤ window s a m := by
    have h := card_nsmul_le_sum (Ico a m) s (s m) fun t ht =>
      hs (ha.trans (mem_Ico.mp ht).1) hm (mem_Ico.mp ht).2.le
    rwa [Nat.card_Ico, nsmul_eq_mul] at h
  have hhi : window s m d ≤ ((d - m : ℕ) : ℝ) * s m := by
    have h := sum_le_card_nsmul (Ico m d) s (s m) fun t ht =>
      hs hm (hm.trans (mem_Ico.mp ht).1) (mem_Ico.mp ht).1
    rwa [Nat.card_Ico, nsmul_eq_mul] at h
  calc window s m d * ((m - a : ℕ) : ℝ)
      ≤ ((d - m : ℕ) : ℝ) * s m * ((m - a : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hhi (Nat.cast_nonneg _)
    _ = ((m - a : ℕ) : ℝ) * s m * ((d - m : ℕ) : ℝ) := by ring
    _ ≤ window s a m * ((d - m : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg _)

private theorem length_split {a m d : ℕ} (ham : a ≤ m) (hmd : m ≤ d) :
    ((d - a : ℕ) : ℝ) = ((m - a : ℕ) : ℝ) + ((d - m : ℕ) : ℝ) := by
  rw [← Nat.cast_add]
  congr 1
  omega

private theorem length_pos {a b : ℕ} (hab : a < b) : (0 : ℝ) < ((b - a : ℕ) : ℝ) :=
  Nat.cast_pos.mpr (Nat.sub_pos_of_lt hab)

/-- Moving the right endpoint to the right does not increase the average. -/
private theorem avg_right (s : ℕ → ℝ) (hs : AntitoneOn s (Set.Ici 1)) {a b d : ℕ}
    (ha : 1 ≤ a) (hab : a < b) (hbd : b ≤ d) :
    window s a d / ((d - a : ℕ) : ℝ) ≤ window s a b / ((b - a : ℕ) : ℝ) := by
  rw [div_le_div_iff₀ (length_pos (hab.trans_le hbd)) (length_pos hab),
    window_split s hab.le hbd, length_split hab.le hbd]
  linarith [adjacent_cross s hs ha hab.le (d := d)]

/-- Moving the left endpoint to the right does not increase the average. -/
private theorem avg_left (s : ℕ → ℝ) (hs : AntitoneOn s (Set.Ici 1)) {a c d : ℕ}
    (ha : 1 ≤ a) (hac : a ≤ c) (hcd : c < d) :
    window s c d / ((d - c : ℕ) : ℝ) ≤ window s a d / ((d - a : ℕ) : ℝ) := by
  rw [div_le_div_iff₀ (length_pos hcd) (length_pos (hac.trans_lt hcd)),
    window_split s hac hcd.le, length_split hac hcd.le]
  linarith [adjacent_cross s hs ha hac (d := d)]

/-- For rewards nonincreasing on `[1, ∞)`, a window whose endpoints both lie weakly to the
right of those of another window has at most the same average. -/
theorem avg_mono (s : ℕ → ℝ) (hs : AntitoneOn s (Set.Ici 1)) {a b c d : ℕ} (ha : 1 ≤ a)
    (hab : a < b) (hcd : c < d) (hac : a ≤ c) (hbd : b ≤ d) :
    window s c d / ((d - c : ℕ) : ℝ) ≤ window s a b / ((b - a : ℕ) : ℝ) :=
  (avg_left s hs ha hac hcd).trans (avg_right s hs ha hab hbd)

end Tripling

#print axioms Tripling.window
#print axioms Tripling.window_split
#print axioms Tripling.window_mono
#print axioms Tripling.avg_mono
