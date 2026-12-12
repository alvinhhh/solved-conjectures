import IntervalReduce

/-! A trade between disjoint prefixes in the absence of a mixed factorization. -/
namespace InfinityGap
open Finset

theorem pure_trade {w b z u : ℕ → ℕ} {i m A x : ℕ}
    (hc : Cuts w b m) (hi : i < m) (hw : 0 < w (i+1))
    (he : w i * b i = w (i+1) * A) (hA : 0 < A) (hB : 0 < b i)
    (hz : prefixMass w z (i+1) = x) (hu : prefixMass w u i = x) (hp : 0 < z (i+1))
    (hdis : ∀ y, prefixMass w y i = x → ∀ j ≤ i, 0 < z j → 0 < y j → False)
    (hmix : ∀ v, prefixMass w v (i+1) = x → 0 < v i → 0 < v (i+1) → False) :
    x = w i * b i ∧ z (i+1) = A ∧ (∀ j ≤ i, z j = 0) := by
  obtain ⟨t, ht, y, hy, _, hle⟩ := reduce_last hc hi hw he hz hu
  have hzero : ∀ j ≤ i, z j = 0 := by
    intro j hj
    by_contra h
    have hpos := Nat.pos_of_ne_zero h
    exact hdis y hy j hj hpos (lt_of_lt_of_le hpos (hle j hj))
  have hmass : prefixMass w z i = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [hzero j (Nat.le_of_lt_succ (mem_range.mp hj)), Nat.mul_zero]
  rw [prefix_succ, hmass, Nat.zero_add, ht] at hz
  cases t with
  | zero => simp [ht] at hp
  | succ t =>
    have ht0 : t = 0 := by
      by_contra h
      obtain ⟨v, hv, vi, vi'⟩ := split_pair (t := t) he
      exact hmix v (hv.trans hz) (vi.symm ▸ hB)
        (vi'.symm ▸ Nat.mul_pos hA (Nat.pos_of_ne_zero h))
    subst t
    rw [Nat.mul_one] at ht hz
    exact ⟨hz.symm.trans he.symm, ht, hzero⟩

theorem pure_prefix {w : ℕ → ℕ} (i B : ℕ) :
    ∃ y, prefixMass w y i = w i * B ∧ Peak y i B := by
  let y := fun j => if j = i then B else 0
  refine ⟨y, ?_, ?_, i, le_rfl, by simp [y]⟩
  · unfold prefixMass
    rw [sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_self i))]
    · simp [y]
    · intro j _ hj
      simp [y, hj]
  · intro j _
    unfold y
    split <;> omega

end InfinityGap
