import StarRamseyOrder
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Find

/-! A counterexample to Miralaei and Shahsiah, Conjecture 5.4,
for three two-leaf stars and one triangle. -/

namespace StarRamsey

/-- The proposed size on the odd branch with r' − 1 ≥ r.
The two arguments are the star-only and clique-only Ramsey orders. -/
def oddPrediction (r' r : ℕ) : ℕ :=
  Nat.choose ((r' - 1) * (r - 1) + 1) 2 - Nat.choose (r' - 1) 2

theorem prediction :
    (3 : ℕ) % 2 = 1 ∧ 5 - 1 ≥ 3 ∧ (5 - 1) * (3 - 1) + 1 = 9 ∧
    oddPrediction 5 3 = 30 := by
  decide

/-- The restricted minimum exists. The explicit host bounds it from above. -/
theorem restricted_upper : ∃ m, IsRestrictedSize 3 1 9 m ∧ m ≤ 28 := by
  classical
  let P := fun e => ∃ G : Graph 9, IsSimple G ∧ edgeCount G = e ∧ Forces 3 1 G
  have witness : P 28 := ⟨host, host_simple, host_edge_count, host_forces⟩
  have existsSize : ∃ e, P e := ⟨28, witness⟩
  refine ⟨Nat.find existsSize, ⟨ramsey_order, Nat.find_spec existsSize, ?_⟩,
    Nat.find_min' existsSize witness⟩
  intro e he
  exact Nat.find_min' existsSize he

/-- The proposed value fails at the actual Ramsey order. -/
theorem counterexample :
    IsRamseyOrder 3 0 5 ∧ IsRamseyOrder 0 1 3 ∧ IsRamseyOrder 3 1 9 ∧
    oddPrediction 5 3 = 30 ∧ ¬ IsRestrictedSize 3 1 9 (oddPrediction 5 3) := by
  refine ⟨star_order, triangle_order, ramsey_order, prediction.2.2.2, ?_⟩
  intro h
  obtain ⟨m, hm, bound⟩ := restricted_upper
  have le : oddPrediction 5 3 ≤ m := h.2.2 hm.2.1
  rw [prediction.2.2.2] at le
  omega

#print axioms prediction
#print axioms restricted_upper
#print axioms counterexample

end StarRamsey
