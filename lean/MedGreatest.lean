import MedFinite

namespace Med

/-- Each midpoint representation in a contributing set survives in the union. -/
theorem greatest {B : Set E} (ev : ∀ q ∈ B, EvenPt q) :
    IsGreatest {L | Mediated B L} (MMS B) := by
  have inc : ∀ L, Mediated B L → L ⊆ MMS B := fun L h _ hx => ⟨L,h,hx⟩
  refine ⟨⟨fun _ hx => low ev (.inl hx), ?_, ?_⟩, fun L h => inc L h⟩
  · rintro x ⟨L,h,hx⟩
    exact h.2.1 hx
  · rintro x ⟨L,h,hx⟩
    rcases h.2.2 hx with hB | ⟨u,hu,v,hv,eu,ev',hne,hmid⟩
    · exact .inl hB
    · exact .inr ⟨u,inc L h hu,v,inc L h hv,eu,ev',hne,hmid⟩

theorem finite_greatest {B : Set E} (e : ∀ q ∈ B, EvenPt q) (f : B.Finite)
    (b : B.Nonempty) : IsGreatest {L | FiniteMediated B L} (finiteMMS B) := by
  refine ⟨?_, fun L h x hx => ⟨L,h,hx⟩⟩
  rw [finite_eq f b]
  have h : Mediated B (MMS B) := (greatest e).1
  exact ⟨h.1,(finite_pts f b).subset h.2.1,fun _ hx => (h.2.1 hx).1,h.2.2⟩

/-- The maximal mediated set of the vertices of a planar even simplex is
one of the two extremal sets. Degenerate triples are allowed as well. -/
theorem dichotomy (u v w : E) (hu : EvenPt u) (hv : EvenPt v) (hw : EvenPt w) :
    ∃ L, IsGreatest {S | FiniteMediated {u,v,w} S} L ∧
      IsGreatest {S | Mediated {u,v,w} S} L ∧
      (L = ({u,v,w} : Set E) ∪ Mid {u,v,w} ∨ L = pts {u,v,w}) := by
  have ev : ∀ q ∈ ({u,v,w} : Set E), EvenPt q := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro q (rfl | rfl | rfl) <;> assumption
  have f : ({u,v,w} : Set E).Finite := by simp
  have b : ({u,v,w} : Set E).Nonempty := Set.insert_nonempty _ _
  refine ⟨MMS {u,v,w}, ?_, greatest ev, planar u v w hu hv hw⟩
  rw [← finite_eq f b]
  exact finite_greatest ev f b

end Med
