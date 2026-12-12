import SplcExtract
import SplcDecision

/-! Composition from the original neighbor-set game, through a valid
rational search instance, back to the original game. -/
namespace ThresholdMarket.Game

variable {V : Type} [Fintype V] [DecidableEq V] (g : Game V)

theorem arc_count : Fintype.card g.Arc ≤ 2 * (3 * Fintype.card V + 2) := by
  rw [← node_count (V := V)]
  exact g.padded.size

theorem sparse_positive : 0 < sparseError (Node V) g.Arc := by
  apply (Rat.cast_pos (K := ℝ)).mp
  rw [sparse_cast]
  exact (accuracy g.network).1

/-- The sparse input is a total instance. Every accepted answer decodes
by reading its reported amounts at the original vertices. -/
theorem sparse_reduction :
    let D := g.network.table Unit
    let ε := sparseError (Node V) g.Arc
    D.Valid ∧ 0 < ε ∧ (∃ x p, D.verify ε x p = true) ∧
    ∀ x p, D.verify ε x p = true →
      g.Solves (fun i => (clipReport (fun v => x (X v,())) i : ℝ)) := by
  have h := g.network.table_valid Unit
  refine ⟨h,g.sparse_positive,h.totality g.sparse_positive,?_⟩
  intro x p ha
  apply g.sparse_report (g.network.accepted ha)
  intro v
  norm_num

/-- For every positive rational error, the indicated integer copy count
is positive and every accepted pair decodes. Only allocations are read. -/
theorem fixed_reduction {e : ℚ} (he : 0 < e) :
    0 < repetitions (Node V) g.Arc e ∧
    ∀ (C : Type) [Fintype C] [Nonempty C],
      repetitions (Node V) g.Arc e ≤ Fintype.card C →
      let D := g.network.table C
      D.Valid ∧ (∃ x p, D.verify e x p = true) ∧
      ∀ x p, D.verify e x p = true →
        g.Solves (fun i => (g.meanReport e (fun v l => x (X v,l)) i : ℝ)) := by
  refine ⟨repetitions_pos he,?_⟩
  intro C _ _ hm
  have h := g.network.table_valid C
  refine ⟨h,h.totality he,?_⟩
  intro x p ha
  apply g.replicated_report he hm (g.network.accepted ha)
  intro v l
  norm_num

end ThresholdMarket.Game

#print axioms ThresholdMarket.Game.arc_count
#print axioms ThresholdMarket.Game.sparse_positive
#print axioms ThresholdMarket.Game.sparse_reduction
#print axioms ThresholdMarket.Game.fixed_reduction
