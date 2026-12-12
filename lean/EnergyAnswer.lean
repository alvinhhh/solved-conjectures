import EnergyWitness
import EnergyPSD
import EnergySpectrum

namespace Energy

theorem mean_degree :
    2 * (graph.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) = 8 := by
  rw [card_edges, card_V]
  norm_num

theorem energy_le : LE graph ≤ 64 := by
  have h := energy_bound graph K mean_degree K_psd residual_psd
  rw [K_trace] at h
  norm_num at h
  exact h

/-- Cazenave, N2b. The graph is connected and has energy at most 64, below 66. -/
theorem counterexample :
    graph.Connected ∧ 2 ≤ Fintype.card V ∧ graph.edgeFinset.card = 160 ∧
    graph.indepNum = 7 ∧
    LE graph < 2 * ((Fintype.card V : ℝ) - (graph.indepNum : ℝ)) := by
  refine ⟨connected, by rw [card_V]; decide, card_edges, indepNum_eq, ?_⟩
  rw [card_V, indepNum_eq]
  exact lt_of_le_of_lt energy_le (by norm_num)

theorem N2b_false :
    ¬ (∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj],
      G.Connected → 2 ≤ Fintype.card W →
      2 * ((Fintype.card W : ℝ) - (G.indepNum : ℝ)) ≤ LE G) := by
  intro h
  obtain ⟨hc,hn,_,_,he⟩ := counterexample
  exact he.not_ge (h V graph hc hn)

#print axioms mean_degree
#print axioms energy_le
#print axioms counterexample
#print axioms N2b_false
end Energy
