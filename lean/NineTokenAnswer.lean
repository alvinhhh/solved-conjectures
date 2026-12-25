import NineTokenWitness
import NineTokenInner
import NineTokenOuter

/-!
The upper bound is unconditional. The two propositions passed as arguments
to the lower bound are the finite search obligations. Their verification by
the C programs is outside these proofs.
-/

namespace NineToken

/-- The inner enumeration must exclude residual covers after the forced
    4-sets have been paid for. The sum form avoids truncated subtraction. -/
def InnerExclusion : Prop :=
  ∀ U : Family, Uniform 3 U → 5 * (missing U).card + 12 * U.card ≤ 368 → Chain U →
    ∀ E G : Family, Uniform 4 E → Uniform 2 G →
      U.card + (missing U).card + E.card + G.card ≤ 44 → ¬ ResidualHit U E G

theorem exclude_inner (search : InnerExclusion) {Q U G : Family} (h : Reduced Q U G)
    (cost : U.card + Q.card + G.card ≤ 44)
    (low : 5 * (missing U).card + 12 * U.card ≤ 368) : False := by
  obtain ⟨E, he, hc, hit⟩ := residual_cover h
  exact search U h.triples low (deletion_chain h.triples low) E G he h.pairs (by omega) hit

theorem lower_bound_of_searches (inner : InnerExclusion) (outer : OuterClassification)
    {D : Selection} (h : Dominates D) : 45 ≤ D.card := by
  by_contra hs
  obtain ⟨Q, U, G, hred, hcost⟩ := reduce_domination h
  have cost : U.card + Q.card + G.card ≤ 44 := by omega
  by_cases low : 5 * (missing U).card + 12 * U.card ≤ 368
  · exact exclude_inner inner hred cost low
  · exact exclude_outer outer hred cost (by omega)

/-- Precisely the attainable cardinalities of dominating sets. -/
def sizes : Set ℕ := {n | ∃ D : Selection, Dominates D ∧ D.card = n}

theorem size_45_attained : 45 ∈ sizes := upper_bound

theorem minimum_of_searches (inner : InnerExclusion) (outer : OuterClassification) :
    IsLeast sizes 45 := by
  refine ⟨size_45_attained, ?_⟩
  rintro n ⟨D, hd, rfl⟩
  exact lower_bound_of_searches inner outer hd

end NineToken

#print axioms NineToken.exclude_inner
#print axioms NineToken.lower_bound_of_searches
#print axioms NineToken.size_45_attained
#print axioms NineToken.minimum_of_searches
