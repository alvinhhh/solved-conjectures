import PivotBound
import PivotEfficiency

namespace GLT

/-- A bound in the marked voters' individual Shapley–Shubik indices.
The endpoint T = sum b and marked weights of one are allowed. -/
theorem marked_quantitative (b : List ℕ) (m : ℕ) (T : ℤ) (hb : ∀ a ∈ b, 0 < a)
    (hl : (m:ℤ) < T) (hu : T ≤ (b.sum:ℤ)) :
    let W : ℚ := m + (b.sum:ℚ)
    (W+1)/(2*W) ≤ markedShapley b m T := by
  rw [marked_eq_complement b m T (by omega) (by omega)]
  exact marked_power_bound b m T hb hl hu

/-- The question posed in Section 7 by Gafni, Lavi and Tennenholtz. -/
theorem section_seven (b : List ℕ) (m : ℕ) (T : ℤ) (hb : ∀ a ∈ b, 2 ≤ a)
    (hl : (m:ℤ) < T) (hu : T < (b.sum:ℤ)) :
    1/2 < markedShapley b m T := by
  rw [marked_eq_complement b m T (by omega) (by omega)]
  exact marked_power_gt_half b m T (fun a ha => Nat.lt_of_succ_le (Nat.le_trans (by decide : 1 ≤ 2) (hb a ha))) hl hu

#print axioms GLT.marked_quantitative
#print axioms GLT.section_seven
end GLT
