import GapCells
import GapAssignment

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IntervalGap
open Set intervalIntegral

variable {L R b c α β s t z u v : ℝ}

theorem balance (h : Least L R b c α β s t z u v) (hp : 0 < α*s + β*t) :
    α * (s*(s-2*(b-z))) = β * (t*(t-2*(z-c))) := by
  apply sub_eq_zero.mp
  apply stationary hp
  intro x
  have hh := sub_nonneg.mpr (h (z+x) u v)
  unfold charge block at hh
  convert hh using 1
  ring

theorem gap_block {A x : ℝ} (ha : 0 < A) (hx : x < 0) :
    A^3/3 < block 0 A x := by
  unfold block
  have h : 0 < A * (x*(x-A)) :=
    mul_pos ha (mul_pos_of_neg_of_neg hx (by linarith))
  linarith only [h]

theorem two_moments (hl : 0 < L) (hr : 0 < R)
    (ha : 0 < α) (hb : 0 < β) (hz : z ∈ Ioo b c) (hy : z < v)
    (ho : ∀ z' v', lossTwo L R b c α β z v ≤ lossTwo L R b c α β z' v') :
    α*L^2 < β*R^2/8 ∧ α*L^3 < β*R^3/3 := by
  let t := cut R (z-c) (v-c)
  have ht : t ∈ Icc 0 R := cut_bounds hr.le _ _
  have hj : lossTwo L R b c α β z v = charge L R b c α β L t z 0 v := by
    unfold lossTwo charge
    rw [outer_unused hl.le (by linarith [hz.1]) (by linarith),
      pair_exact hr.le (by linarith)]
    have hh : block L L (b-0) = 0 := by simp [block]
    rw [hh, add_zero]
  have hmin : Least L R b c α β L t z 0 v := by
    intro z' u' v'
    rw [← hj]
    exact (ho z' v').trans (pair_charge_le hl ht ha hb b c z' u' v')
  have hcomp := (ho (b-L/2) (c+R/2)).trans (separated hl hr ha hb b c)
  rw [hj] at hcomp
  unfold charge at hcomp
  have hh : block L L (b-0) = 0 := by simp [block]
  rw [hh, add_zero] at hcomp
  have hlower := mul_lt_mul_of_pos_left (gap_block hl (sub_neg.mpr hz.1)) ha
  have hzero := mul_nonneg hb.le (add_nonneg (block_pos ht.1 (z-c)) (block_pos ht.2 (v-c)))
  have hlarge : t < R := by
    by_contra! hk
    have heq := le_antisymm ht.2 hk
    rw [heq, show block R R (v-c) = 0 by simp [block], add_zero] at hcomp
    have hlower' := mul_lt_mul_of_pos_left (gap_block hr (sub_neg.mpr hz.2)) hb
    linarith only [hcomp, hlower, hlower', show 0 < α * L^3 by positivity,
      show 0 < β * R^3 by positivity]
  have hbound := push_bound (A := R) (z := z-c) (u := v-c) (s := t)
    rfl ht.1 hlarge (outer_right hmin hb hlarge)
  have hbal := balance hmin (add_pos_of_pos_of_nonneg (mul_pos ha hl) (mul_nonneg hb.le ht.1))
  have hbig : α*L^2 < α*(L*(L-2*(b-z))) := by
    rw [sq]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (by linarith [hz.1]) hl) ha
  constructor
  · exact hbig.trans_le (hbal.le.trans ((mul_le_mul_of_nonneg_left hbound hb.le).trans
      (by rw [← mul_div_assoc])))
  · linarith only [hcomp, hlower, hzero]

#print axioms balance
#print axioms gap_block
#print axioms two_moments
end IntervalGap
