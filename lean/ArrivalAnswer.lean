import ArrivalReduction
import ArrivalLimit

/-! No improvement in the achievable ratio from degree ordering. -/
namespace Arrivals

/-- The restricted promise of at most two degree values suffices. -/
theorem two_levels_suffice (c : ℝ) (h : TwoLevels c) : Unrestricted c :=
  global_of_finite (two_degrees h)

/-- Kim, Section 7, first question. Any ratio attained under degree order
can also be attained on unknown horizons in arbitrary vertex order. -/
theorem degree_order (c : ℝ) (h : Ordered c) : Unrestricted c := by
  apply two_levels_suffice
  intro U inst s d hs _
  exact h U s d hs

end Arrivals

#print axioms Arrivals.two_levels_suffice
#print axioms Arrivals.degree_order
