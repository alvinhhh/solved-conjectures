import BackupDouble
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-! A connected triangle-free graph on which one ordinary cop suffices and
two cops are needed when the robber may attack. -/
namespace Backup
open Finset

/-- A lone cop never catches a robber who starts out of reach: the robber
waits until the cop comes next to it, then eliminates that cop. -/
private theorem alone_evades {V I : Type} [DecidableEq I] {G : SimpleGraph V}
    {S : Finset I} {p : I → V} {v : V} (h : Win G true S p v) :
    S.card ≤ 1 → (∀ i ∈ S, ¬ Near G (p i) v) → False := by
  induction h with
  | take i hi near => exact fun _ safe => safe i hi near
  | @play S p v q move _ ih =>
    intro few safe
    by_cases close : ∃ i ∈ S, Near G (q i) v
    · obtain ⟨i, hi, near⟩ := close
      have ne : v ≠ q i := by
        intro eq
        have back := move i hi
        rw [← eq] at back
        exact safe i hi back
      have empty : S.erase i = ∅ := by
        rw [← card_eq_zero, card_erase_of_mem hi]
        omega
      refine ih (q i) near.symm (S.erase i) (Or.inr ⟨rfl, ne, i, hi, rfl, rfl⟩) ?_ ?_
      · simp [empty]
      · simp [empty]
    · exact ih v (Near.refl G v) S (Or.inl rfl) few
        (fun i hi near => close ⟨i, hi, near⟩)

/-- Without a dominating vertex a single cop loses to attacks. -/
private theorem one_fails {V : Type} [Nonempty V] {G : SimpleGraph V}
    (far : ∀ x, ∃ v, ¬ Near G x v) (j : ℕ) (hj : j < 2) : ¬ Wins G true j := by
  rintro ⟨p, hp⟩
  have start : ∃ v, ∀ i, ¬ Near G (p i) v := by
    by_cases zero : j = 0
    · subst zero
      exact ⟨Classical.arbitrary V, fun i => i.elim0⟩
    · obtain rfl : j = 1 := by omega
      obtain ⟨v, hv⟩ := far (p 0)
      refine ⟨v, fun i => ?_⟩
      rw [Subsingleton.elim i 0]
      exact hv
  obtain ⟨v, hv⟩ := start
  exact alone_evades (hp v) (by simp; omega) (fun i _ => hv i)

private theorem path_near (x y : Fin 4) :
    Near (SimpleGraph.pathGraph 4) x y ↔
      x.val = y.val ∨ x.val + 1 = y.val ∨ y.val + 1 = x.val := by
  simp only [Near, SimpleGraph.pathGraph_adj, Fin.ext_iff]

private theorem path_far (x : Fin 4) :
    ∃ v, ¬ Near (SimpleGraph.pathGraph 4) x v := by
  simp only [path_near]
  revert x
  decide

private theorem path_wins : Wins (SimpleGraph.pathGraph 4) false 1 := by
  refine ⟨fun _ => 1, fun v => ?_⟩
  by_cases near : Near (SimpleGraph.pathGraph 4) 1 v
  · exact Win.take 0 (mem_univ _) near
  · have last : v.val = 3 := by
      rw [path_near] at near
      have bound := v.isLt
      change ¬ (1 = v.val ∨ 1 + 1 = v.val ∨ v.val + 1 = 1) at near
      omega
    refine Win.play (fun _ => 2) (fun _ _ => (path_near 1 2).mpr (by decide)) ?_
    intro w hw T reply
    rcases reply with rfl | ⟨no, _⟩
    · refine Win.take 0 (mem_univ _) ((path_near 2 w).mpr ?_)
      have step := (path_near v w).mp hw
      have bound := w.isLt
      change 2 = w.val ∨ 2 + 1 = w.val ∨ w.val + 1 = 2
      omega
    · cases no

/-- The path on four vertices has thresholds one and two. -/
theorem one_pair : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    G.Connected ∧ (∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x) ∧
      Exact G false 1 ∧ Exact G true 2 := by
  refine ⟨Fin 4, inferInstance, SimpleGraph.pathGraph 4,
    SimpleGraph.connected_pathGraph_add_one 3, ?_, ?_⟩
  · intro x y z
    simp only [SimpleGraph.pathGraph_adj]
    omega
  · exact thresholds (k := 1) path_wins (fun j hj => one_fails path_far j (by omega))

end Backup

#print axioms Backup.one_pair
