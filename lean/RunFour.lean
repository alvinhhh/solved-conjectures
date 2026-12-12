import RunPeriod

/-! Runs on four letters occupy disjoint intervals. -/
namespace RunLength
open Finset

/-- A period-two run fills all four positions and forces alternating letters. -/
private theorem two_unique {α : Type*} {w : ℕ → α} {r s : Segment}
    (hr : IsRun w 4 r) (hs : IsRun w 4 s) (hp : r.p = 2) : r = s := by
  have br := hr.bounds
  have bs := hs.bounds
  by_cases hq : s.p = 2
  · exact overlap (i := 0) hr hs (by omega) (by omega) (by omega) (by omega) (by omega)
  have ne : w 0 ≠ w 1 := by
    intro h
    have shift : ∀ t < 1, w (0+t) = w (0+1+t) := by
      intro t ht
      rw [show t = 0 by omega]
      exact h
    exact hr.primitive (i := 0) (by omega) (by omega) 1 1 (by decide) (by decide)
      (by omega) shift shift
  have h02 : w 0 = w 2 := by
    simpa only [hp] using hr.per 0 (by omega) (by omega)
  have h13 : w 1 = w 3 := by
    simpa only [hp] using hr.per 1 (by omega) (by omega)
  have adj := hs.per s.a le_rfl (by omega)
  rw [show s.p = 1 by omega] at adj
  exfalso
  apply ne
  obtain h | h | h : s.a = 0 ∨ s.a = 1 ∨ s.a = 2 := by omega
  · rw [h] at adj
    exact adj
  · rw [h] at adj
    exact h02.trans adj.symm
  · rw [h] at adj
    exact h02.trans (adj.trans h13.symm)

private theorem disjoint_bound {u : Finset Segment} {n : ℕ}
    (hb : ∀ r ∈ u, r.b ≤ n)
    (hd : (u : Set Segment).PairwiseDisjoint fun r => Ico r.a r.b) :
    (∑ r ∈ u, (r.b-r.a)) ≤ n := by
  have sub : (u.biUnion fun r => Ico r.a r.b) ⊆ range n := by
    intro i hi
    rw [mem_biUnion] at hi
    obtain ⟨r, hr, hir⟩ := hi
    exact mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hir).2 (hb r hr))
  have h := card_le_card sub
  rw [card_biUnion hd, card_range] at h
  simpa only [Nat.card_Ico] using h

theorem four {α : Type*} (w : ℕ → α) : total w 4 ≤ 4 := by
  unfold total
  refine disjoint_bound (fun _ hr => (mem_runs.mp hr).bound) ?_
  intro r hr s hs hne
  have h := mem_runs.mp hr
  have k := mem_runs.mp hs
  refine disjoint_left.mpr fun i hi hj => hne ?_
  by_cases hp : r.p = 2
  · exact two_unique h k hp
  by_cases hq : s.p = 2
  · exact (two_unique k h hq).symm
  have br := h.bounds
  have bs := k.bounds
  have ir := mem_Ico.mp hi
  have is' := mem_Ico.mp hj
  exact overlap h k (by omega) ir.1 (by omega) is'.1 (by omega)

end RunLength
