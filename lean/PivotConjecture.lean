import PivotVote
import PivotDummy
import PivotSharp

namespace GLT

/-- Gafni, Lavi and Tennenholtz, Conjecture 6.1. Each entry of g is the
list of identities chosen by one original voter. The aggregate is taken
over all marked labels, even when a weight is one or zero. -/
theorem conjecture_six_one (g : List (List ℕ)) (m : ℕ) (T : ℤ)
    (hg : ∀ c ∈ g, 0 < c.sum) (ht : 0 < T) (hu : T ≤ (m:ℤ)+g.flatten.sum) :
    markedShapley (g.map List.sum) m T ≤ 2 * markedShapley g.flatten m T :=
  allow_dummy positive_splitting g m T hg ht hu

/-- An equivalent input format with the original list and quota given first. -/
theorem simultaneous_splitting (a : List ℕ) (m : ℕ) (T : ℤ)
    (ha : ∀ x ∈ a, 0 < x) (ht : 0 < T) (hu : T ≤ (m:ℤ) + a.sum)
    (g : List (List ℕ)) (hs : g.map List.sum = a) :
    markedShapley a m T ≤ 2 * markedShapley g.flatten m T := by
  subst a
  rw [conserved_total] at hu
  exact conjecture_six_one g m T (fun c hc => ha c.sum (List.mem_map.mpr ⟨c,hc,rfl⟩)) ht hu

#print axioms GLT.conjecture_six_one
#print axioms GLT.simultaneous_splitting
end GLT
