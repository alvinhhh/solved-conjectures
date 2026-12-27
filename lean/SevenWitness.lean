import SevenFanEvents

/-! No law on an isolated triple and its complementary triples can dominate
the eight-atom example. Two explicit horizons suffice. -/
namespace SevenCoupons
noncomputable section
open Finset

theorem fan_obstruction (q : Law) (hq : Distribution q) (x : Triple) (hi : Isolated q x) :
    uncovered fanLaw 3 univ < uncovered q 3 univ ∨
    uncovered fanLaw 380 univ < uncovered q 380 univ := by
  by_cases h : uncovered fanLaw 3 univ < uncovered q 3 univ
  · exact Or.inl h
  right
  rw [fan_three,isolated_failure_three q hq x hi] at h
  have hf : (63 : ℝ)/128 ≤ q x := by
    by_contra! he
    have hd : q x < 65/128 := by linarith
    nlinarith [mul_pos (sub_pos.mpr he) (sub_pos.mpr hd)]
  calc
    _ ≤ 7 * (47/96 : ℝ)^380 := largest_upper fanLaw fan_valid _ _ fan_misses
    _ < (63/128 : ℝ)^380 := by
      have h₁ : (221/200 : ℝ) * (47/96)^19 ≤ (63/128)^19 := by norm_num
      have h₂ : (7 : ℝ) < (221/200)^20 := by norm_num
      rw [show 380 = 19 * 20 by decide, pow_mul, pow_mul]
      refine (mul_lt_mul_of_pos_right h₂ (pow_pos (pow_pos (by norm_num) _) _)).trans_le ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) h₁ _
    _ ≤ (q x)^380 := pow_le_pow_left₀ (by norm_num) hf _
    _ ≤ _ := repeat_lower q hq x _ _ (subset_univ _)

theorem no_common_law :
    ∃ p : Law, Distribution p ∧
      ∀ (x : Triple) (h : ℝ), 0 ≤ h → h ≤ 1 → ¬dominates (blockLaw x h) p := by
  refine ⟨fanLaw,fan_valid,?_⟩
  intro x h hl hu hd
  rcases fan_obstruction _ (block_distribution x h hl hu) x (block_properties x h).1 with h₃|ht
  · exact (hd 3).not_gt h₃
  · exact (hd 380).not_gt ht

end
end SevenCoupons
