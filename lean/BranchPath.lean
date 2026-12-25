import BranchAnswer

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace BranchOrder

/-- Reciprocal height for midpoint 1/b. Endpoints are geometric only. -/
def arc (b r : ℝ) := max r (max b (1 - 2 * (1 - b) * r))

variable {b r s : ℝ}

theorem arc_valid (hb : 1/2 ≤ b) (hb' : b < 1) (hr : 0 < r) (hr' : r < 1) :
    Valid (arc b r) r := by
  refine ⟨?_, le_max_left _ _, ?_⟩
  · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
    nlinarith
  · exact max_lt hr' (max_lt hb' (by nlinarith))

theorem arc_right (hb : b ≤ 1) (hr : 1/2 ≤ r) : arc b r = max r b := by
  unfold arc
  rw [max_eq_left (show 1 - 2 * (1 - b) * r ≤ b by nlinarith)]

theorem arc_corners (hb : 1/2 ≤ b) (hb' : b ≤ 1) :
    arc b 0 = 1 ∧ arc b (1/2) = b ∧ arc b 1 = 1 := by
  refine ⟨?_, (arc_right hb' le_rfl).trans (max_eq_right hb), ?_⟩
  · simp [arc, max_eq_right hb']
  · rw [arc_right hb' (by norm_num), max_eq_left hb']

theorem arc_order (F : Frame) (hb : 1/2 ≤ b) (hb' : b < 1)
    (hr : 0 < r) (hrs : r ≤ s) (hs : s < 1) :
    Cx (branch F (arc b s) s) (branch F (arc b r) r) := by
  apply (ordered_iff F (arc_valid hb hb' hr (hrs.trans_lt hs))
    (arc_valid hb hb' (hr.trans_le hrs) hs) hrs).mpr
  unfold arc
  by_cases h : max b (1 - 2 * (1 - b) * s) ≤ s
  · exact Or.inr (max_eq_left h)
  · rw [max_eq_right (le_of_not_ge h)]
    exact Or.inl (le_trans (max_le_max le_rfl (by nlinarith)) (le_max_right _ _))

/-- If b is the least reciprocal height, each later value is forced. -/
theorem forced_right (F : Frame) {A : ℝ}
    (h : Valid b (1/2)) (k : Valid A s) (hs : 1/2 ≤ s) (hmin : b ≤ A)
    (hc : Cx (branch F A s) (branch F b (1/2))) : A = max s b := by
  refine le_antisymm ?_ (max_le k.upper hmin)
  rcases (ordered_iff F h k hs).mp hc with e|e
  · exact e.trans (le_max_right _ _)
  · exact e.le.trans (le_max_left _ _)

end BranchOrder

#print axioms BranchOrder.arc
#print axioms BranchOrder.arc_valid
#print axioms BranchOrder.arc_right
#print axioms BranchOrder.arc_corners
#print axioms BranchOrder.arc_order
#print axioms BranchOrder.forced_right
