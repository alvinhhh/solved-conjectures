import RunWindows
import RunPeriod

namespace RunLength
open Finset

/-- Number of full squares in the run with root length equal to its period, excluding period one. -/
def windows (r : Segment) : ℕ :=
  if 2 ≤ r.p then r.b + 1 - 2 * r.p - r.a else 0

private def windowPairs (r : Segment) : Finset (ℕ × ℕ) :=
  if 2 ≤ r.p then Ico r.a (r.b + 1 - 2 * r.p) ×ˢ {r.p} else ∅

private theorem card_windowPairs (r : Segment) : (windowPairs r).card = windows r := by
  by_cases hp : 2 ≤ r.p <;> simp [windowPairs, windows, hp]

private theorem window_spec {r : Segment} {x : ℕ × ℕ} (h : x ∈ windowPairs r) :
    x.2 = r.p ∧ 2 ≤ r.p ∧ r.a ≤ x.1 ∧ x.1 + 2 * r.p ≤ r.b := by
  unfold windowPairs at h
  split at h
  · obtain ⟨hi, hp⟩ := mem_product.mp h
    obtain ⟨ha, hb⟩ := mem_Ico.mp hi
    exact ⟨mem_singleton.mp hp, by assumption, ha, by omega⟩
  · exact (notMem_empty _ h).elim

theorem square_total {α : Type*} (w : ℕ → α) (n : ℕ) :
    (∑ r ∈ runs w n, windows r) ≤ windowsBound n := by
  have hd : (runs w n : Set Segment).PairwiseDisjoint windowPairs := by
    intro r hr s hs hne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨hp, _, ha, hb⟩ := window_spec hx
    obtain ⟨hq, _, hc, he⟩ := window_spec hy
    exact hne (overlap (mem_runs.mp hr) (mem_runs.mp hs) (hp.symm.trans hq)
      ha (by omega) hc (by omega))
  calc
    _ = ((runs w n).biUnion windowPairs).card := by
      rw [card_biUnion hd]
      exact sum_congr rfl fun r _ => (card_windowPairs r).symm
    _ ≤ windowsBound n := by
      apply windows_bound (w := w)
      intro x hx
      obtain ⟨r, hr, h⟩ := mem_biUnion.mp hx
      obtain ⟨he, hp, ha, hb⟩ := window_spec h
      have run := mem_runs.mp hr
      rw [he]
      exact ⟨run.square hp ha hb, hb.trans run.bound⟩

end RunLength
