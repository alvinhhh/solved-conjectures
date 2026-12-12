import DirectionOrder
import DirectionEndpoint

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CriticalDirection
open Set

theorem good_iff {c : ℝ} : Good c ↔ -1 ≤ c ∧ c ≤ endpoint :=
  ⟨fun h => feasible_iff.mp (good_feasible h),
    fun h => strong_good (feasible_strong (feasible_iff.mpr h))⟩

theorem strong_iff {c : ℝ} : Strong c ↔ -1 ≤ c ∧ c ≤ endpoint :=
  ⟨fun h => good_iff.mp (strong_good h), fun h => feasible_strong (feasible_iff.mpr h)⟩

theorem endpoint_strict : Strong endpoint :=
  strong_iff.mpr ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans endpoint_range.1, le_rfl⟩

theorem upper_witness :
    ∃ a b h : ℝ, 0 < a ∧ a < b ∧ 0 < h ∧ a+h ≤ b+rightBound*h ∧
    ¬ MonotoneOn (fun t => density a b t / density (a+h) (b+rightBound*h) t) (Ioi 0) := by
  by_contra! he
  exact upper_fails (good_feasible he)

theorem failing_slopes : {c : ℝ | 0 < c ∧ ¬ Good c} = Ioi endpoint := by
  ext c
  simp only [mem_ofPred_eq, mem_Ioi, good_iff]
  constructor
  · rintro ⟨hc, hf⟩
    exact lt_of_not_ge (fun h => hf ⟨by linarith, h⟩)
  · intro h
    exact ⟨endpoint_range.1.trans_lt h, fun h' => h.not_ge h'.2⟩

theorem no_first_failure : ¬ ∃ c, IsLeast {c : ℝ | 0 < c ∧ ¬ Good c} c := by
  rw [failing_slopes]
  rintro ⟨c, hc, hl⟩
  obtain ⟨d, hd, hdc⟩ := exists_between (mem_Ioi.mp hc)
  exact hdc.not_ge (hl (mem_Ioi.mpr hd))

theorem infimum_of_failures : sInf {c : ℝ | 0 < c ∧ ¬ Good c} = endpoint := by
  rw [failing_slopes, csInf_Ioi]

#print axioms good_iff
#print axioms strong_iff
#print axioms endpoint_strict
#print axioms upper_witness
#print axioms failing_slopes
#print axioms no_first_failure
#print axioms infimum_of_failures
end CriticalDirection
