import RunPeriod

namespace RunLength
open Finset

/-- Equal-period runs have at most one start in each block of length p + 1.
The last start must leave room for two full periods. -/
theorem capacity {α : Type*} {w : ℕ → α} {n p : ℕ} (hp : 0 < p) :
    ((runs w n).filter (fun r => r.p = p)).card ≤ (n + 2) / (p + 1) - 1 := by
  have hd : 0 < p + 1 := by omega
  have block (a : ℕ) : a < a / (p + 1) * (p + 1) + (p + 1) := by
    rw [← Nat.succ_mul]
    exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  rw [← card_range ((n + 2) / (p + 1) - 1)]
  apply card_le_card_of_injOn (fun r : Segment => r.a / (p + 1))
  · intro r hr
    obtain ⟨hr, he⟩ := mem_filter.mp hr
    have h := (mem_runs.mp hr).bounds
    have upper : r.a / (p + 1) + 2 ≤ (n + 2) / (p + 1) := by
      apply (Nat.le_div_iff_mul_le hd).mpr
      rw [Nat.add_mul]
      have := Nat.div_mul_le_self r.a (p + 1)
      omega
    apply mem_range.mpr
    change r.a / (p + 1) < (n + 2) / (p + 1) - 1
    omega
  · intro r hr s hs he
    obtain ⟨hr, er⟩ := mem_filter.mp hr
    obtain ⟨hs, es⟩ := mem_filter.mp hs
    have rr := mem_runs.mp hr
    have rs := mem_runs.mp hs
    change r.a / (p + 1) = s.a / (p + 1) at he
    have br := block r.a
    have bs := block s.a
    have lr := Nat.div_mul_le_self r.a (p + 1)
    have ls := Nat.div_mul_le_self s.a (p + 1)
    rw [he] at br lr
    have := rr.room
    have := rs.room
    exact overlap (i := max r.a s.a) rr rs (er.trans es.symm)
      (le_max_left _ _) (by omega) (le_max_right _ _) (by omega)

end RunLength
