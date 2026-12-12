import LineBinary
import SplcSearch

/-! Every accepted string for the constructed market, in any
numbering of its participants and projects, yields a game solution. -/
namespace ThresholdMarket.Game
open SplcMarket.Binary

variable {V : Type} [Fintype V] [DecidableEq V] (g : Game V) {N M : ℕ}

theorem sparse_binary
    (u : Person (Node V) g.Arc × Unit ≃ Fin N)
    (v : Good (Node V) g.Arc × Unit ≃ Fin M) :
    let t := instanceTape (g.network.schedule Unit) u v (sparseError (Node V) g.Arc)
    (parse t).isSome = true ∧ (∃ y, verify t y = true) ∧
    ∀ y, verify t y = true →
      g.Solves (fun i => (clipReport (fun j => amounts v y (X j,())) i : ℝ)) := by
  obtain ⟨a,b,c⟩ := number_search _ u v _ (g.network.schedule_valid Unit) g.sparse_positive
  refine ⟨a,b,?_⟩
  intro y hy
  obtain ⟨p,h⟩ := c y hy
  apply g.sparse_report ((g.network.schedule_iff Unit _ _ _).mp h)
  intro j
  norm_num

theorem fixed_binary {e : ℚ} (he : 0 < e)
    (u : Person (Node V) g.Arc × Fin (repetitions (Node V) g.Arc e) ≃ Fin N)
    (v : Good (Node V) g.Arc × Fin (repetitions (Node V) g.Arc e) ≃ Fin M) :
    let r := repetitions (Node V) g.Arc e
    let t := instanceTape (g.network.schedule (Fin r)) u v e
    (parse t).isSome = true ∧ (∃ y, verify t y = true) ∧
    ∀ y, verify t y = true →
      g.Solves (fun i => (g.meanReport e (fun j l => amounts v y (X j,l)) i : ℝ)) := by
  let r := repetitions (Node V) g.Arc e
  let : NeZero r := ⟨(repetitions_pos he).ne'⟩
  have hm : repetitions (Node V) g.Arc e ≤ Fintype.card (Fin r) :=
    (Fintype.card_fin r).symm.le
  obtain ⟨a,b,c⟩ := number_search _ u v _ (g.network.schedule_valid (Fin r)) he
  refine ⟨a,b,?_⟩
  intro y hy
  obtain ⟨p,h⟩ := c y hy
  apply g.replicated_report he hm ((g.network.schedule_iff (Fin r) _ _ _).mp h)
  intro j l
  norm_num

end ThresholdMarket.Game

#print axioms ThresholdMarket.Game.sparse_binary
#print axioms ThresholdMarket.Game.fixed_binary
