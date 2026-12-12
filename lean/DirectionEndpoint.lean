import DirectionLower
import DirectionUpper

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace CriticalDirection
open Set

def endpoint : ℝ := sInf {r : ℝ | ∃ x y : ℝ,
  0 < x ∧ x < y ∧ first y x < 0 ∧ r = first x y / (-first y x)}

private theorem ratios_nonempty :
    {r : ℝ | ∃ x y : ℝ, 0 < x ∧ x < y ∧ first y x < 0 ∧
      r = first x y / (-first y x)}.Nonempty := by
  classical
  by_contra h
  apply upper_fails
  intro x y hx hxy
  have hb : 0 ≤ first y x := by
    by_contra! hb
    exact h ⟨first x y / (-first y x), x, y, hx, hxy, hb, rfl⟩
  have hr : 0 ≤ rightBound := by norm_num [rightBound]
  exact add_nonneg (first_pos hx hxy.le).le (mul_nonneg hr hb)

private theorem ratios_bounded :
    BddBelow {r : ℝ | ∃ x y : ℝ, 0 < x ∧ x < y ∧ first y x < 0 ∧
      r = first x y / (-first y x)} := by
  refine ⟨0, ?_⟩
  rintro r ⟨x, y, hx, hxy, hb, rfl⟩
  exact (div_pos (first_pos hx hxy.le) (neg_pos.mpr hb)).le

theorem feasible_iff {c : ℝ} : Feasible c ↔ -1 ≤ c ∧ c ≤ endpoint := by
  constructor
  · intro hc
    refine ⟨feasible_lower hc, le_csInf ratios_nonempty ?_⟩
    rintro r ⟨x, y, hx, hxy, hb, rfl⟩
    apply (le_div_iff₀ (neg_pos.mpr hb)).mpr
    have h := hc x y hx hxy
    unfold L at h
    nlinarith
  · rintro ⟨hc, he⟩ x y hx hxy
    by_cases hb : first y x < 0
    · have hr : endpoint ≤ first x y / (-first y x) :=
        csInf_le ratios_bounded ⟨x, y, hx, hxy, hb, rfl⟩
      have hm := (le_div_iff₀ (neg_pos.mpr hb)).mp (he.trans hr)
      unfold L
      nlinarith
    · have hm := minus_one hx hxy
      have hp := mul_nonneg (show 0 ≤ c + 1 by linarith) (le_of_not_gt hb)
      unfold L at *
      nlinarith

theorem endpoint_range : 0 ≤ endpoint ∧ endpoint < rightBound := by
  constructor
  · apply le_csInf ratios_nonempty
    rintro r ⟨x, y, hx, hxy, hb, rfl⟩
    exact (div_pos (first_pos hx hxy.le) (neg_pos.mpr hb)).le
  · by_contra! h
    apply upper_fails
    exact feasible_iff.mpr ⟨by norm_num [rightBound], h⟩

#print axioms endpoint
#print axioms feasible_iff
#print axioms endpoint_range
end CriticalDirection
