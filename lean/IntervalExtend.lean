import IntervalStep

/-! Extending a prefix by zeros and selecting consecutive lengths around a gap. -/
namespace InfinityGap
open Finset

theorem extend_prefix {w z : ℕ → ℕ} {k m : ℕ} (hkm : k ≤ m) :
    ∃ u : ℕ → ℕ, prefixMass w u m = prefixMass w z k ∧
      (∀ j ≤ k, u j = z j) ∧ (∀ j, k < j → u j = 0) := by
  let u := fun j => if j ≤ k then z j else 0
  have left (j : ℕ) (hj : j ≤ k) : u j = z j := ite_eq_left hj
  have right (j : ℕ) (hj : k < j) : u j = 0 := ite_eq_right (not_le.mpr hj)
  refine ⟨u, ?_, left, right⟩
  calc
    prefixMass w u m = prefixMass w u k := by
      unfold prefixMass
      symm
      apply sum_subset (range_mono (Nat.succ_le_succ hkm))
      intro j _ hj
      rw [mem_range] at hj
      rw [right j (by omega), Nat.mul_zero]
    _ = prefixMass w z k := by
      apply sum_congr rfl
      intro j hj
      rw [left j (Nat.le_of_lt_succ (mem_range.mp hj))]

theorem extend_length {w : ℕ → ℕ} {k m x p : ℕ} (hkm : k ≤ m)
    (h : FiberLength w k x p) : FiberLength w m x p := by
  obtain ⟨z, hx, hb, i, hi, he⟩ := h
  obtain ⟨u, hu, left, right⟩ := extend_prefix (w := w) (z := z) hkm
  refine ⟨u, hu.trans hx, ?_, i, hi.trans hkm, (left i hi).trans he⟩
  intro j _
  by_cases hj : j ≤ k
  · rw [left j hj]
    exact hb j hj
  · rw [right j (lt_of_not_ge hj)]
    exact Nat.zero_le _

theorem gap_inside {w : ℕ → ℕ} {m x p q : ℕ} (hpq : p < q)
    (hl : ∃ r ≤ p, FiberLength w m x r)
    (hr : ∃ r, q ≤ r ∧ FiberLength w m x r)
    (hg : ∀ r, p < r → r < q → ¬ FiberLength w m x r) :
    ∃ u v, u ≤ p ∧ q ≤ v ∧ FiberLength w m x u ∧ FiberLength w m x v ∧
      ∀ r, u < r → r < v → ¬ FiberLength w m x r := by
  classical
  obtain ⟨a, ha, hla⟩ := hl
  obtain ⟨b, hb, hrb⟩ := hr
  let lo := (range (p+1)).filter (FiberLength w m x)
  let hi := (range (b+1)).filter (fun r => p < r ∧ FiberLength w m x r)
  obtain ⟨u, hu, hmax⟩ := lo.exists_max_image id
    ⟨a, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ha), hla⟩⟩
  obtain ⟨v, hv, hmin⟩ := hi.exists_min_image id
    ⟨b, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self b), lt_of_lt_of_le hpq hb, hrb⟩⟩
  obtain ⟨hup, hlu⟩ := mem_filter.mp hu
  obtain ⟨hvb, hpv, hrv⟩ := mem_filter.mp hv
  have hvb' := mem_range.mp hvb
  refine ⟨u, v, Nat.le_of_lt_succ (mem_range.mp hup), ?_, hlu, hrv, ?_⟩
  · exact le_of_not_gt fun hvq => hg v hpv hvq hrv
  · intro r hur hrv' hr
    by_cases h : r ≤ p
    · exact (not_le.mpr hur) (hmax r (mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le h), hr⟩))
    · exact (not_le.mpr hrv') (hmin r (mem_filter.mpr
        ⟨mem_range.mpr (hrv'.trans hvb'), lt_of_not_ge h, hr⟩))

end InfinityGap
