import IntervalBasic
import Mathlib.Data.Finset.Max

/-! Removing one copy from two factorizations with a common coordinate. -/
namespace InfinityGap
open Finset

theorem peak_exists (z : ℕ → ℕ) (m : ℕ) : ∃ p, Peak z m p := by
  obtain ⟨i, hi, hmax⟩ := (range (m+1)).exists_max_image z
    ⟨0, mem_range.mpr (Nat.succ_pos m)⟩
  exact ⟨z i, fun k hk => hmax k (mem_range.mpr (Nat.lt_succ_of_le hk)),
    i, Nat.le_of_lt_succ (mem_range.mp hi), rfl⟩

private def addCopy (z : ℕ → ℕ) (j i : ℕ) := z i + if i = j then 1 else 0

private theorem split_copy {z : ℕ → ℕ} {j : ℕ} (hj : 0 < z j) :
    ∃ t, z = addCopy t j := by
  refine ⟨fun i => z i - if i = j then 1 else 0, ?_⟩
  funext i
  by_cases he : i = j
  · subst i
    simp [addCopy, Nat.sub_add_cancel hj]
  · simp [addCopy, he]

private theorem copy_mass {w z : ℕ → ℕ} {j m : ℕ} (hj : j ≤ m) :
    prefixMass w (addCopy z j) m = prefixMass w z m + w j := by
  simp only [prefixMass, addCopy, Nat.mul_add, sum_add_distrib]
  apply congrArg (_ + ·)
  rw [sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le hj))]
  · simp
  · intro i _ hi
    simp [hi]

private theorem copy_bounds (z : ℕ → ℕ) (j i : ℕ) :
    z i ≤ addCopy z j i ∧ addCopy z j i ≤ z i + 1 := by
  unfold addCopy
  split <;> omega

theorem shorten {w u v : ℕ → ℕ} {m x p q j : ℕ} (_hw : 0 < w j) (hj : j ≤ m)
    (hu : prefixMass w u m = x) (hv : prefixMass w v m = x)
    (hlo : BoundedBy u m p) (hhi : ∃ i ≤ m, q ≤ v i) (huj : 0 < u j) (hvj : 0 < v j)
    (hgap : ∀ r : ℕ, p < r → r < q → ¬ FiberLength w m x r) :
    (∃ r ≤ p, FiberLength w m (x-w j) r) ∧
    (∃ r, q ≤ r+1 ∧ FiberLength w m (x-w j) r) ∧
    (∀ r : ℕ, p < r → r+1 < q → ¬ FiberLength w m (x-w j) r) := by
  obtain ⟨u', rfl⟩ := split_copy huj
  obtain ⟨v', rfl⟩ := split_copy hvj
  rw [copy_mass hj] at hu hv
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := peak_exists u' m
    obtain ⟨i, hi, he⟩ := hr.2
    refine ⟨r, ?_, u', by omega, hr⟩
    rw [← he]
    exact le_trans (copy_bounds u' j i).1 (hlo i hi)
  · obtain ⟨r, hr⟩ := peak_exists v' m
    obtain ⟨i, hi, hq⟩ := hhi
    refine ⟨r, ?_, v', by omega, hr⟩
    exact le_trans hq (le_trans (copy_bounds v' j i).2 (Nat.succ_le_succ (hr.1 i hi)))
  · rintro r hpr hrq ⟨z, hz, hr⟩
    obtain ⟨s, hs⟩ := peak_exists (addCopy z j) m
    obtain ⟨i, hi, hir⟩ := hr.2
    obtain ⟨k, hk, hks⟩ := hs.2
    refine hgap s ?_ ?_ ⟨addCopy z j, ?_, hs⟩
    · rw [← hir] at hpr
      exact lt_of_lt_of_le hpr (le_trans (copy_bounds z j i).1 (hs.1 i hi))
    · rw [← hks]
      exact lt_of_le_of_lt (le_trans (copy_bounds z j k).2 (Nat.succ_le_succ (hr.1 k hk))) hrq
    · rw [copy_mass hj, hz, Nat.sub_add_cancel (by omega)]

end InfinityGap
