import GapBalance

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IntervalGap
open Set intervalIntegral

variable {L R b c α β : ℝ}

theorem right_exclusion (hl : 0 < L) (hr : 0 < R) (ha : 0 < α) (hb : 0 < β)
    (h2 : α*L^2 < β*R^2/8) (h3 : α*L^3 < β*R^3/3) :
    ¬ GapThree L R b c α β := by
  rintro ⟨z, u, v, hz, hu, hv, ho⟩
  let s := cut L (b-z) (b-u)
  let t := cut R (z-c) (v-c)
  have hs : s ∈ Icc 0 L := cut_bounds hl.le _ _
  have ht : t ∈ Icc 0 R := cut_bounds hr.le _ _
  have hslt : s < L := cut_lt hl (sub_neg.mpr hz.1) (by linarith [hu.1])
  have hj : lossThree L R b c α β z u v = charge L R b c α β s t z u v := by
    unfold lossThree charge
    rw [triple_swap R, drop_far hl.le (by linarith [hz.1]) (by linarith [hz.2, hv.1]),
      drop_far hr.le (by linarith [hz.2]) (by linarith [hz.1, hu.2]),
      pair_exact hl.le (by linarith [hz.1, hu.2]),
      pair_exact hr.le (by linarith [hz.2, hv.1])]
  have hmin : Least L R b c α β s t z u v := by
    intro z' u' v'
    rw [← hj]
    exact (ho z' u' v').trans (triple_charge_le hs ht ha hb b c z' u' v')
  have hcomp := (ho _ _ _).trans (divided hl hr ha hb b c)
  rw [hj] at hcomp
  have hcost := (charge_nonneg_left hs ht ha hb b c z u v).trans hcomp
  have htgt : R/8 < t := by
    by_contra! hk
    have hsub : 7*R/8 ≤ R-t := by linarith
    have hi := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsub 3) hb.le
    linarith only [hi, hcost, h3, show 0 < β*R^3 by positivity]
  have htpos : 0 < t := by linarith
  have hbal := balance hmin (add_pos_of_nonneg_of_pos (mul_nonneg ha.le hs.1) (mul_pos hb htpos))
  have hp := mul_le_mul_of_nonneg_left (push_bound (A := L) (z := b-z) (u := b-u)
    (s := s) rfl hs.1 hslt (outer_left hmin ha hslt)) ha.le
  have hneg := mul_pos (mul_pos hb htpos) (sub_pos.mpr hz.2)
  have hx := mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ htgt (by positivity) (by decide : (2:ℕ) ≠ 0)) hb
  linarith only [hbal, hp, h2, hneg, hx]

#print axioms right_exclusion
end IntervalGap
