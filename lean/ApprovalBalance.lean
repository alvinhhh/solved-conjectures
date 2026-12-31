import ApprovalCharge

namespace ApprovalBound
noncomputable section

/-- Time and loss are measured in units of the reciprocal lottery scale.
M and F are the two remaining sums. -/
def ledger (e r M F X : ℝ) :=
  X + allowance e + 20/81*F + 81/170*reserve M + e*(1-r) - 3/8*r

structure Record (a F j e r M f X : ℝ) : Prop where
  tick : 0 ≤ a
  time : 0 ≤ j
  slots : 0 ≤ e
  mass : 0 ≤ r
  pace : j*a ≤ (1+e)*r
  loss : ledger e r M f X ≤ 1/50 + 20/81*F + 81/170*reserve (8/3)

variable {a F j e r M f X h m y : ℝ}

namespace Record

theorem start (ha : 0 ≤ a) (F M : ℝ) : Record a F 0 0 0 M F 0 := by
  refine ⟨ha,le_rfl,le_rfl,le_rfl,by simp,?_⟩
  have hx : allowance 0 = 1/50 := by norm_num [allowance]
  unfold ledger
  rw [hx]
  linarith only [reserve_top M]

theorem finish (s : Record a F j e r M f X) (hr : r ≤ 1) (hm : 0 ≤ M) (hf : 0 ≤ f) :
    X ≤ 8/9 * (1 - delta + delta*F) := by
  have hp := s.loss
  unfold ledger at hp
  unfold delta
  linarith only [hp, reserve_cost, allowance_nonneg e, reserve_nonneg hm, hf, hr,
    mul_nonneg s.slots (sub_nonneg.mpr hr)]

theorem cover (s : Record a F j e r M f X) (b : Flow a r M h m y)
    (active : r < j*h) :
    Record a F (j+1) e (r+h) (M-m) (f-y) (X+a-delta*y) := by
  have ht := b.cover_time s.slots s.mass s.time active s.pace
  have new : a ≤ (1+e)*h :=
    ht.trans (mul_le_mul_of_nonneg_right (add_le_add (zeta_le M) (le_refl e)) b.nonneg)
  refine ⟨s.tick, by linarith only [s.time],s.slots,add_nonneg s.mass b.nonneg,
    by linarith only [s.pace,new],?_⟩
  have old := s.loss
  unfold ledger at old ⊢
  linarith only [old,ht,b.cover_price]

theorem score (s : Record a F j e r M f X) (b : Flow a r M h m y) :
    Record a F (j+1) (e+a) (r+h) (M-m) (f-y) X := by
  have hu := (mul_le_mul_of_nonneg_left b.mass s.tick).trans b.mean
  refine ⟨s.tick,by linarith only [s.time],add_nonneg s.slots s.tick,
    add_nonneg s.mass b.nonneg,?_,?_⟩
  · linarith only [s.pace,hu,mul_nonneg (add_nonneg s.slots s.tick) b.nonneg]
  · have old := s.loss
    unfold ledger at old ⊢
    linarith only [old,b.score_price,b.score_cost s.tick s.slots s.mass]

end Record

end
end ApprovalBound
