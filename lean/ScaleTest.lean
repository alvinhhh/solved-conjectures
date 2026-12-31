import ScaleWindows
import PhaseError

namespace ScaleTest

/-- Failure shifts for the output must already invalidate a premise.
The admissible shift set may be arbitrary. -/
theorem inclusion_iff (U : Set ℝ) (H K P Q F G : ℝ → ℝ) :
    ScaleWindows.badShifts F G ∩ U ⊆
      ScaleWindows.badShifts H K ∪ ScaleWindows.badShifts P Q ↔
    ∀ a ∈ U, (∀ t, K t ≤ H (t+a)) → (∀ t, Q t ≤ P (t+a)) →
      ∀ t, G t ≤ F (t+a) := by
  constructor
  · intro h a ha hH hP t
    apply le_of_not_gt
    intro he
    rcases h ⟨⟨t, he⟩, ha⟩ with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact hx.not_ge (hH x)
    · exact hx.not_ge (hP x)
  · rintro h a ⟨⟨t, ht⟩, ha⟩
    by_contra hn
    have hH : ∀ s, K s ≤ H (s+a) :=
      fun s => le_of_not_gt (fun hlt => hn (Or.inl ⟨s, hlt⟩))
    have hP : ∀ s, Q s ≤ P (s+a) :=
      fun s => le_of_not_gt (fun hlt => hn (Or.inr ⟨s, hlt⟩))
    exact ht.not_ge (h a ha hH hP t)


end ScaleTest
