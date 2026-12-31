import PrimarySizes
import PrimaryRelabel
import PrimaryTriPos
import PrimaryTriNeg

/-! Primary conjugacy in a permutation group with one extra transformation. -/

namespace PrimaryTrans

theorem tri_iff {G : Family Tri} (H : GroupOn G) :
    Good G ↔ Trivial G ∨ Full G := by
  constructor
  · exact tri_good_necessary H
  · intro h
    exact h.elim trivial_good tri_full_good

/-- Araújo et al., Problem 7.2. The set need not be finite. -/
theorem classification {X : Type} {G : Family X} (H : GroupOn G) :
    Good G ↔ Trivial G ∨ (AtMostThree X ∧ Full G) := by
  refine classification_of_three ?_ H
  intro Y K h lab
  exact relabel_three h lab tri_iff

end PrimaryTrans
