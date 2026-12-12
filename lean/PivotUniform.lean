import PivotOrders
import PivotCoalitions
import PivotConjecture

namespace GLT

/-- Sum, over marked labels, of the pivotal indicator averaged over all
orders of the whole electorate. This is Definition 3.1 with labelled voters. -/
noncomputable def uniformPower (b : List ℕ) (m : ℕ) (T : ℤ) : ℚ :=
  ∑ i : Fin b.length, orderMean (Sum.inl i : Voter b m) (pivotIndicator b m T i)

theorem uniform_eq_marked (b : List ℕ) (m : ℕ) (T : ℤ) :
    uniformPower b m T = markedShapley b m T := by
  unfold uniformPower
  simp only [order_mean]
  exact coalitions_eq_marked b m T

/-- Conjecture 6.1 for literal uniform permutations and simultaneous splits. -/
theorem splitting_uniform (a : List ℕ) (m : ℕ) (T : ℤ)
    (ha : ∀ x ∈ a, 0 < x) (ht : 0 < T) (hu : T ≤ (m:ℤ) + a.sum)
    (g : List (List ℕ)) (hs : g.map List.sum = a) :
    uniformPower a m T ≤ 2 * uniformPower g.flatten m T := by
  rw [uniform_eq_marked, uniform_eq_marked]
  exact simultaneous_splitting a m T ha ht hu g hs

/-- The sharpness family has one original voter of weight k and k
marked fragments of weight one, with k-1 other units and quota k. -/
theorem splitting_ratio (k : ℕ) (hk : 1 ≤ k) :
    uniformPower [k] (k-1) k / uniformPower (List.replicate k 1) (k-1) k =
      2 - 1 / (k : ℚ) := by
  rw [uniform_eq_marked, uniform_eq_marked]
  exact sharp_ratio k hk

theorem splitting_sharp (c : ℚ) (hc : c < 2) :
    ∃ k : ℕ, 1 ≤ k ∧ c < uniformPower [k] (k-1) k /
      uniformPower (List.replicate k 1) (k-1) k := by
  simp only [uniform_eq_marked]
  exact sharp_constant c hc

/-- The quantitative form of the final section's pivot question. -/
theorem boundary_uniform (b : List ℕ) (m : ℕ) (T : ℤ) (hb : ∀ x ∈ b, 0 < x)
    (hl : (m:ℤ) < T) (hu : T ≤ (b.sum:ℤ)) :
    let W : ℚ := m + (b.sum:ℚ)
    (W+1)/(2*W) ≤ uniformPower b m T := by
  rw [uniform_eq_marked]
  exact marked_quantitative b m T hb hl hu

#print axioms GLT.uniform_eq_marked
#print axioms GLT.splitting_uniform
#print axioms GLT.splitting_ratio
#print axioms GLT.splitting_sharp
#print axioms GLT.boundary_uniform
end GLT
