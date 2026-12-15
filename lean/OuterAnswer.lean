import OuterResult
import OuterConnect

namespace PeripheralCut

open SimpleGraph

/-- The periphery is itself a minimum cut and consists of exactly k vertices. -/
theorem counterexamples (k : ℕ) (hk : 6 ≤ k) :
    ∃ (G : SimpleGraph (Vertex (Fin k))) (P : Finset (Vertex (Fin k))),
      Fintype.card (Vertex (Fin k)) = 13 * k ∧
      connectedAt G k ∧ G.ediam = 4 ∧ P.card = k ∧
      (∀ v, v ∈ P ↔ G.eccent v = G.ediam) ∧
      ∀ S : Finset (Vertex (Fin k)), S.card = k →
        (∀ v ∈ S, G.eccent v = G.ediam) → ¬ remains G S := by
  obtain ⟨f,hf⟩ := tag_map k hk
  obtain ⟨hcard,hper,huniq⟩ := terminal_set hf
  simp only [Fintype.card_fin] at hcard huniq
  refine ⟨graph f, Finset.univ.image Sum.inl, ?_, ?_, (metric hf).1, hcard, hper, ?_⟩
  · simp only [Vertex, Room, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    omega
  · simpa only [Fintype.card_fin] using robust f hf
  · intro S hc hp
    rw [huniq S hc hp]
    exact separate f hf

end PeripheralCut

#print axioms PeripheralCut.counterexamples
