import PowerBasic
import Mathlib.Order.Interval.Finset.Nat

namespace RationalPower.Balance

variable {α : Type*} [DecidableEq α]

theorem phase_slot (w X : ℕ → α) (n p v : ℕ)
    (hmiss : block X (p - 1) (v + 1) ∉ factors w n)
    (y : List α) (hy : y ∈ factors w n) {s : ℕ} (hs : s < p)
    (hl : 2 * p ≤ y.length) (hword : y = block X s y.length) :
    ∃ j ∈ Finset.Ico p v, s < min p (j + 1 - p) ∧ y = block X s (2 * p + v - 1 - j) := by
  have hshort : y.length < p - 1 - s + (v + 1) := by
    by_contra h
    obtain ⟨i, hi, hblock⟩ := (mem_factors w n y).mp hy
    have hagree := (block_agree w X i s y.length).mp (hblock.trans hword)
    apply hmiss
    rw [mem_factors, block_length]
    refine ⟨i + (p - 1 - s), by omega, (block_agree _ _ _ _ _).mpr ?_⟩
    intro d hd
    rw [Nat.add_assoc, hagree (p - 1 - s + d) (by omega)]
    congr 1
    omega
  let j := 2 * p + v - 1 - y.length
  refine ⟨j, Finset.mem_Ico.mpr ⟨by unfold j; omega, by unfold j; omega⟩,
    lt_min hs (by unfold j; omega), ?_⟩
  rw [show 2 * p + v - 1 - j = y.length by unfold j; omega]
  exact hword

end RationalPower.Balance
