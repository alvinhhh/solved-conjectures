import IntervalBasic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace InfinityGap
open Finset

variable {w b z : ℕ → ℕ} {m i A t : ℕ}

def translated (i t v j : ℕ) : ℕ :=
  (if j = 0 then t else 0) + (if j = i then v else 0)

private theorem translated_mass (w : ℕ → ℕ) (i t v k : ℕ) :
    prefixMass w (translated i t v) k = w 0 * t + (if i < k+1 then w i * v else 0) := by
  simp only [prefixMass, translated, Nat.mul_add, mul_ite, Nat.mul_zero, sum_add_distrib,
    sum_ite_eq', mem_range, ite_eq_left (Nat.zero_lt_succ k)]

theorem translated_value (w : ℕ → ℕ) (i t v k : ℕ) (hi : i ≤ k) :
    prefixMass w (translated i t v) k = w 0 * t + w i * v := by
  rw [translated_mass, ite_eq_left (Nat.lt_succ_of_le hi)]

theorem translated_below (w : ℕ → ℕ) (i t v k : ℕ) (hi : k < i) :
    prefixMass w (translated i t v) k = w 0 * t := by
  rw [translated_mass, ite_eq_right (show ¬ i < k+1 by omega), Nat.add_zero]

theorem translated_peak (i t v k : ℕ) (hi : 0 < i) (hk : i ≤ k) :
    Peak (translated i t v) k (max t v) := by
  have hzero : translated i t v 0 = t := by simp [translated, hi.ne]
  have hi' : translated i t v i = v := by simp [translated, hi.ne']
  constructor
  · intro j _
    by_cases hj : j = 0
    · rw [hj, hzero]; exact le_max_left _ _
    by_cases he : j = i
    · rw [he, hi']; exact le_max_right _ _
    simp [translated, hj, he]
  · rcases le_total t v with h | h
    · exact ⟨i, hk, hi'.trans (max_eq_right h).symm⟩
    · exact ⟨0, Nat.zero_le _, hzero.trans (max_eq_left h).symm⟩

private theorem mass_mono (w z : ℕ → ℕ) {j k : ℕ} (h : j ≤ k) :
    prefixMass w z j ≤ prefixMass w z k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => rw [prefix_succ]; exact ih.trans (Nat.le_add_right _ _)

theorem split_translation (hc : Cuts w b m) (hi : i < m) (hw : 0 < w 0)
    (hw' : ∀ j k : ℕ, j ≤ k → k ≤ m → w j ≤ w k)
    (he : w i * b i = w (i+1) * A) (ht : w 0 * t < w i * b i)
    (hz : prefixMass w z m = w 0 * t + w i * b i) :
    prefixMass w z i = w 0 * t + w i * b i ∨ BoundedBy z m (max t A) := by
  have hcon := hc m le_rfl i hi z (translated (i+1) t A) (by
    rw [translated_value w _ _ _ _ hi, hz, he])
  rw [translated_below w _ _ _ _ (Nat.lt_succ_self i)] at hcon
  by_cases hsmall : prefixMass w z i < w i * b i
  · right
    unfold Nat.ModEq at hcon
    rw [Nat.mod_eq_of_lt hsmall, Nat.mod_eq_of_lt ht] at hcon
    intro j hj
    rcases le_or_gt j i with h | h
    · have hle : w 0 * z j ≤ w 0 * t :=
        calc
          _ ≤ w j * z j := Nat.mul_le_mul_right _ (hw' 0 j (Nat.zero_le _) hj)
          _ ≤ prefixMass w z i := prefix_term h
          _ = _ := hcon
      exact (Nat.le_of_mul_le_mul_left hle hw).trans (le_max_left _ _)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      have hleft := mass_mono w z (show i ≤ k by omega)
      have hright := mass_mono w z hj
      rw [prefix_succ, hz] at hright
      have hle : w (i+1) * z (k+1) ≤ w (i+1) * A :=
        calc
          _ ≤ w (k+1) * z (k+1) := Nat.mul_le_mul_right _ (hw' _ _ h hj)
          _ ≤ _ := by omega
      have hpos := hw.trans_le (hw' 0 (i+1) (Nat.zero_le _) hi)
      exact (Nat.le_of_mul_le_mul_left hle hpos).trans (le_max_right _ _)
  · left
    have hle := mass_mono w z hi.le
    have hd := Nat.le_of_dvd (show 0 < prefixMass w z i - w 0 * t by omega) hcon.symm.dvd'
    omega

end InfinityGap
