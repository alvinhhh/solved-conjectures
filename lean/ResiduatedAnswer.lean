import ResiduatedUnique
import ResiduatedFamily

namespace PiciuDanChirtes

/-- The open problem, its least possible size and classification at that size.
The size bound requires no finiteness hypothesis on a competing algebra. -/
theorem classification :
    (Residuated Six.exampleL ∧ ProductMeet Six.exampleL ∧ ¬ Combined Six.exampleL) ∧
    (∀ {α : Type} (L : Algebra α), Residuated L → ProductMeet L → ¬ Combined L →
      (∃ a b c d e f : α, [a,b,c,d,e,f].Nodup) ∧
      (HasSix α → Nonempty (Iso L Six.exampleL))) ∧
    (∀ {β : Type} (M : Family.BoundedLattice β),
      Residuated (Family.algebra M) ∧ ProductMeet (Family.algebra M) ∧
      (Combined (Family.algebra M) ↔ ∀ x y, M.le x y ∨ M.le y x)) := by
  refine ⟨⟨Six.laws, Six.equality, Six.failure⟩, ?_, ?_⟩
  · intro α L h p q
    exact ⟨h.minimum p q, fun six => h.unique_six six p q⟩
  · intro β M
    exact ⟨Family.laws M, Family.productMeet M, Family.combined_iff_total M⟩

end PiciuDanChirtes
