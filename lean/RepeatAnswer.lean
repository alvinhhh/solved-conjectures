import RepeatValid
import Mathlib.Data.Nat.Choose.Basic

namespace OrderCover
open Finset

private theorem compare_choose {k n b t : ℕ} (h : k ≤ n)
    (s : b * k.factorial * (n-k).factorial < n.factorial * t) :
    b < n.choose k * t := by
  rw [← Nat.choose_mul_factorial_mul_factorial h,
      mul_right_comm (n.choose k * k.factorial) _ t,
      mul_right_comm (n.choose k) _ t] at s
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right s)

private theorem numerical : 3 * 2^224 < Nat.choose 224 113 * ((113+1)/2) :=
  compare_choose (by decide) (by decide +kernel)

/-- The universal edge-count bound of Theorem 6 fails under the
repeated-label convention. The designated label is always first. -/
theorem open_five :
    ∃ E : Finset (Edge ℕ), repeated (List.range 224) E ∧
      E.card < Nat.choose 224 113 * ((113+1)/2) := by
  obtain ⟨E,h,b⟩ := repeated_valid (List.range 224) List.nodup_range (by simp)
  rw [List.length_range] at b
  exact ⟨E,h,lt_of_le_of_lt ((Nat.le_add_right _ 3).trans b) numerical⟩

end OrderCover

#print axioms OrderCover.open_five
