import BackupGame
import Mathlib.Logic.Equiv.Fin.Basic

/-! Doubling every cop turns a strategy without attacks into one which
tolerates them. After an attack the surviving twin stands on the robber. -/
namespace Backup
open Finset

/-- Labels in `J` follow the label `f j`. Every active label of the ordinary
strategy has two distinct active followers. -/
private theorem win_of_twins {V I J : Type} [DecidableEq I] [DecidableEq J]
    {G : SimpleGraph V} (f : J → I) (A : Finset J) {S : Finset I} {p : I → V} {v : V}
    (h : Win G false S p v) (label : ∀ j ∈ A, f j ∈ S)
    (cover : ∀ i ∈ S, ∃ j ∈ A, f j = i)
    (twin : ∀ j ∈ A, ∃ t ∈ A, t ≠ j ∧ f t = f j) :
    Win G true A (fun j => p (f j)) v := by
  induction h with
  | take i hi near =>
    obtain ⟨j, hj, rfl⟩ := cover i hi
    exact Win.take j hj near
  | play q move _ ih =>
    refine Win.play (fun j => q (f j)) (fun j hj => move (f j) (label j hj)) ?_
    intro w hw T reply
    rcases reply with rfl | ⟨_, _, j, hj, hit, rfl⟩
    · exact ih w hw _ (Or.inl rfl) label cover
    · obtain ⟨t, ht, ne, same⟩ := twin j hj
      refine Win.take t (mem_erase.mpr ⟨ne, ht⟩) (Or.inl ?_)
      exact (congrArg q same).trans hit

private theorem other_ne : ∀ b : Fin 2, b + 1 ≠ b := by decide

/-- Twice as many cops suffice when the robber may attack. -/
theorem doubling {V : Type} {G : SimpleGraph V} {k : ℕ}
    (h : Wins G false k) : Wins G true (2*k) := by
  obtain ⟨p, hp⟩ := h
  let e : Fin 2 × Fin k ≃ Fin (2*k) := finProdFinEquiv
  refine ⟨fun j => p (e.symm j).2, fun v => ?_⟩
  refine win_of_twins (fun j => (e.symm j).2) univ (hp v)
    (fun _ _ => mem_univ _) (fun i _ => ⟨e (0, i), mem_univ _, by simp⟩) ?_
  intro j _
  refine ⟨e ((e.symm j).1 + 1, (e.symm j).2), mem_univ _, ?_, by simp⟩
  intro eq
  have key := congrArg (fun x => (e.symm x).1) eq
  simp only [Equiv.symm_apply_apply] at key
  exact other_ne _ key

/-- An ordinary strategy with `k` cops and evasion of fewer than `2*k` cops
in the attacking game determine both thresholds. -/
theorem thresholds {V : Type} {G : SimpleGraph V} {k : ℕ}
    (up : Wins G false k) (lo : ∀ j, j < 2*k → ¬ Wins G true j) :
    Exact G false k ∧ Exact G true (2*k) :=
  ⟨⟨up, fun j hj hw => lo (2*j) (by omega) (doubling hw)⟩, doubling up, lo⟩

end Backup

#print axioms Backup.doubling
#print axioms Backup.thresholds
