import ColourBlocks
import ColourLocal
import ColourLift
import ColourLabels

/-!
The test uses a recursive integer bound. It suffices to connect each
colouring to a fixed proper colouring with an unused colour.
-/

namespace ColourPatch

def cutoff (n : ℕ) := blockBound n 1 + n + 1

variable {V : Type} [Fintype V] (G : SimpleGraph V)

theorem test_iff [DecidableEq V] :
    Recolourable G ↔ Test G (cutoff (Fintype.card V)) := by
  constructor
  · intro h U C _ _ p hp _ _
    exact h U C p hp
  · intro h U C _ _ p hp hsp f g hf hg
    classical
    obtain ⟨w, hw, hs⟩ := hsp
    have hl : shortRoutes (Independent G) (blockBound (Fintype.card V) 1 +
        Fintype.card V + 1) C := local_routes h
    exact (connect_copies bounded_blocks hl hp hf hw hs).trans
      (walk_reverse (connect_copies bounded_blocks hl hp hg hw hs))

/-- Huang, Ma and Zhang's question on all positive clique blowups. -/
theorem finite_characterization :
    Recolourable G ↔ FiniteTest G (cutoff (Fintype.card V)) := by
  classical
  constructor
  · intro h m u p hp
    exact h _ _ p hp
  · intro h
    exact (test_iff G).mpr (finite_to_test h)

end ColourPatch
