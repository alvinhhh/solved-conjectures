import SplcHard
import SplcJoin

/-! Search reductions on the original two-segment input. Each proof uses
the size checks of the actual encoded instance, after common subdivision.
The initial games may be empty, have sinks or contain self loops. -/
namespace ThresholdMarket.Game

variable {V : Type} [Fintype V] [DecidableEq V] (g : Game V)

theorem sparse_search :
    let S := g.network.schedule Unit
    let ε := sparseError (Node V) g.Arc
    S.Valid ∧ 0 < ε ∧ (∃ x p, S.pieces.verify ε x p = true) ∧
    ∀ x p, S.pieces.verify ε x p = true →
      g.Solves (fun i => (clipReport (fun v => x (X v,())) i : ℝ)) := by
  have h := g.network.schedule_valid Unit
  have he := g.sparse_positive
  obtain ⟨ht,hs⟩ := h.search he
  refine ⟨h,he,ht,?_⟩
  intro x p hv
  have ha := (g.network.schedule_iff Unit _ _ _).mp (((hs x p).mp hv).1)
  apply g.sparse_report ha
  intro v
  norm_num

/-- Exactly `⌈10^70 e⌉ N³` copies of each buyer and good. The allocation
coordinates alone suffice, and all construction constants are rational. -/
theorem fixed_search {e : ℚ} (he : 0 < e) :
    let r := repetitions (Node V) g.Arc e
    let : NeZero r := ⟨(repetitions_pos he).ne'⟩
    let S := g.network.schedule (Fin r)
    S.Valid ∧ (∃ x p, S.pieces.verify e x p = true) ∧
    ∀ x p, S.pieces.verify e x p = true →
      g.Solves (fun i => (g.meanReport e (fun v l => x (X v,l)) i : ℝ)) := by
  let r := repetitions (Node V) g.Arc e
  let : NeZero r := ⟨(repetitions_pos he).ne'⟩
  have hm : repetitions (Node V) g.Arc e ≤ Fintype.card (Fin r) :=
    (Fintype.card_fin r).symm.le
  have h := g.network.schedule_valid (Fin r)
  obtain ⟨ht,hs⟩ := h.search he
  refine ⟨h,ht,?_⟩
  intro x p hv
  have ha := (g.network.schedule_iff (Fin r) _ _ _).mp (((hs x p).mp hv).1)
  apply g.replicated_report he hm ha
  intro v l
  norm_num

end ThresholdMarket.Game

#print axioms ThresholdMarket.Game.sparse_search
#print axioms ThresholdMarket.Game.fixed_search
