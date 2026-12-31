import ApprovalFlow

namespace ApprovalBound
noncomputable section
open Finset
variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq C]
    {A : I → Finset C} {μ : Masses I} {W : Finset C}

namespace Ticket
variable (T : Ticket A μ)

def Good (W : Finset C) : Prop :=
  Safe A μ W ∧ ∃ e B,
    Record T.L⁻¹ (∑ i, T.f i) W.card e (represented A μ W)
      (∑ i ∈ absent A W, T.volume i) (∑ i ∈ absent A W, T.f i) (T.L⁻¹ * B) ∧
    Budget W (score A T.w) B

theorem initial : T.Good ∅ := by
  refine ⟨Safe.start _ _, 0, 0, ?_, ?_⟩
  · simpa [absent, represented_empty] using
      Record.start (inv_pos.mpr T.scale_pos).le (∑ i, T.f i) (∑ i, T.volume i)
  · intro t _
    simp

theorem valid [Nonempty I] (a : T.Good W) : JR A μ W ∧ Efficient A W := by
  obtain ⟨x, e, B, cnt, h⟩ := a
  refine ⟨x.jr, h.efficient T.w_pos univ_nonempty ?_⟩
  have bound := cnt.finish (represented_le A μ W)
    (sum_nonneg fun i _ => T.volume_nonneg i) (sum_nonneg fun i _ => (T.f_pos i).le)
  rw [inv_mul_eq_div, div_le_iff₀ T.scale_pos] at bound
  rw [T.total]
  linarith only [bound]

omit [Fintype C] in
theorem rest_eq (W : Finset C) (c : C) (v : I → ℝ) :
    ∑ i ∈ absent A (insert c W), v i =
      (∑ i ∈ absent A W, v i) - ∑ i ∈ fresh A W c, v i := by
  linarith only [fresh_absent A W c v]

theorem next (W : Finset C) (a : T.Good W) (hne : W ≠ univ) :
    ∃ c, c ∉ W ∧ T.Good (insert c W) := by
  obtain ⟨safe, e, B, cnt, hB⟩ := a
  obtain ⟨b, hb, hbest⟩ := choose_unselected W hne (gain A μ W)
  by_cases need : represented A μ W < (W.card : ℝ)*gain A μ W b
  · have hg := T.scaled_gain W (c := b) fun d hd _ => hbest d hd
    let y := ∑ i ∈ fresh A W b, T.f i
    refine ⟨b, hb, safe.step hb (.inl hbest), e, B + (1-delta*T.L*y), ?_,
      T.cover_budget hB hb⟩
    have adj : T.L⁻¹ * (B + (1-delta*T.L*y)) =
        T.L⁻¹*B + T.L⁻¹ - delta*y := by
      have hi := inv_mul_cancel₀ T.scale_pos.ne'
      linarith only [congrArg (fun x : ℝ => delta*y*x) hi]
    rw [card_insert_of_notMem hb,Nat.cast_add,Nat.cast_one,represented_insert,
      rest_eq W b T.volume,rest_eq W b T.f,adj]
    exact cnt.cover hg need
  · obtain ⟨c, hc, price, best⟩ := T.best_score W hne
    have hg := T.scaled_gain W best
    have no : ∀ d, d ∉ W → (W.card : ℝ)*gain A μ W d ≤ represented A μ W :=
      fun d hd => (mul_le_mul_of_nonneg_left (hbest _ hd) (Nat.cast_nonneg _)).trans
        (le_of_not_gt need)
    refine ⟨c, hc, safe.step hc ?_, e+T.L⁻¹, B, ?_, T.score_budget hB hc price⟩
    · right
      rcases hg.nonneg.eq_or_lt with zero | pos
      · have hmean := (mul_le_mul_of_nonneg_left hg.mass cnt.tick).trans hg.mean
        exact .inl ⟨no, nonpos_of_mul_nonpos_right (hmean.trans zero.ge) (inv_pos.mpr T.scale_pos)⟩
      · exact .inr ⟨no, pos⟩
    · rw [card_insert_of_notMem hc, Nat.cast_add, Nat.cast_one, represented_insert,
        rest_eq W c T.volume, rest_eq W c T.f]
      exact cnt.score hg

theorem ranking [Nonempty I] (T : Ticket A μ) : ∃ l, Solves A μ l := by
  obtain ⟨l, nodup, cov, h⟩ := order_from_steps T.Good T.initial T.next
  exact ⟨l, nodup, cov, fun k hk => T.valid (h k hk)⟩

end Ticket
end
end ApprovalBound
