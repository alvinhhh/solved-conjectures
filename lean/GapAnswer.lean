import GapExclude

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IntervalGap
open Set intervalIntegral

theorem reflect_two (L R b c α β z v : ℝ) :
    lossTwo R L (-c) (-b) β α (-z) (-v) = lossTwo L R b c α β z v := by
  unfold lossTwo
  simp only [neg_sub_neg]
  exact add_comm _ _

theorem reflect_three (L R b c α β z u v : ℝ) :
    lossThree R L (-c) (-b) β α (-z) (-v) (-u) = lossThree L R b c α β z u v := by
  unfold lossThree
  simp only [neg_sub_neg]
  rw [triple_swap R, triple_swap L, add_comm]

theorem reflect_hit {L R b c α β : ℝ} (h : GapThree L R b c α β) :
    GapThree R L (-c) (-b) β α := by
  obtain ⟨z, u, v, hz, hu, hv, hmin⟩ := h
  refine ⟨-z, -v, -u, ⟨neg_lt_neg hz.2, neg_lt_neg hz.1⟩,
    ⟨by linarith [hv.2], by linarith [hv.1]⟩,
    ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_⟩
  intro z' u' v'
  rw [reflect_three]
  have he := reflect_three L R b c α β (-z') (-v') (-u')
  simp only [neg_neg] at he
  rw [he]
  exact hmin _ _ _

theorem no_simultaneous {L R b c α β : ℝ}
    (hl : 0 < L) (hr : 0 < R) (ha : 0 < α) (hb : 0 < β) :
    ¬ (GapTwo L R b c α β ∧ GapThree L R b c α β) := by
  rintro ⟨⟨z, v, hz, hne, ho⟩, h3⟩
  rcases lt_or_gt_of_ne hne with h | h
  · have hz' : -z ∈ Ioo (-c) (-b) := ⟨neg_lt_neg hz.2, neg_lt_neg hz.1⟩
    have ho' : ∀ z' v', lossTwo R L (-c) (-b) β α (-z) (-v) ≤
        lossTwo R L (-c) (-b) β α z' v' := by
      intro z' v'
      rw [reflect_two]
      have he := reflect_two L R b c α β (-z') (-v')
      simp only [neg_neg] at he
      rw [he]
      exact ho _ _
    obtain ⟨h2, hc⟩ := two_moments hr hl hb ha hz' (neg_lt_neg h) ho'
    exact right_exclusion hr hl hb ha h2 hc (reflect_hit h3)
  · obtain ⟨h2, hc⟩ := two_moments hl hr ha hb hz h ho
    exact right_exclusion hl hr ha hb h2 hc h3

/-- The answer to Open 3.18 for any two nondegenerate separated intervals. -/
theorem open_318 {a b c d p : ℝ} (hab : a < b) (_hbc : b < c)
    (hcd : c < d) (hp : 0 < p) (hp' : p < 1) :
    ¬ (GapTwo (b-a) (d-c) b c (p/(b-a)) ((1-p)/(d-c)) ∧
       GapThree (b-a) (d-c) b c (p/(b-a)) ((1-p)/(d-c))) :=
  no_simultaneous (sub_pos.mpr hab) (sub_pos.mpr hcd)
    (div_pos hp (sub_pos.mpr hab)) (div_pos (sub_pos.mpr hp') (sub_pos.mpr hcd))

#print axioms reflect_two
#print axioms reflect_three
#print axioms reflect_hit
#print axioms no_simultaneous
#print axioms open_318
end IntervalGap
